import Collatz.Community.Ledger.DyadicBlockDenominators
import Collatz.Community.Ledger.TwicePrimeHeightDenominators

/-!
# Actual odd-prime-power block cycles

Supporting Cycle Arithmetic work under the existing individual-norms part,
attributed to GPT-6.1-Sol. Let p >= 3 be prime, r >= 1, m = p^r,
g = p*m, and let the actual word consist of g copies of a positive
internal word u followed by seams a + eps(j+1) - eps(j), with eps <= H < a.
Write S = sum u + a. If the word has primitive rotations and
(2*g*2^H)^8 <= 2^S, `no_affine_cycle_of_primitive` excludes every natural
closed trajectory for this word. Under 3^(length u+1) < 2^S, the quantitative
result is 2^(g*S) < den(cycleRoot(word))^4.

The highest prime-power cyclotomic polynomial is used with a reduced
profile of degree below m*(p-1). Primitivity supplies its nonvanishing.
The integer resultant is bounded and retained as a nonunit loss in the
actual denominator cancellation over a possibly composite modulus.

Credit: accepted DyadicBlockDenominators supplies the base numerator estimate;
TwicePrimeHeightDenominators supplies the arbitrary-height actual-word and
Sylvester-resultant adapters. Their BlockUnit/PrimeBlock word definitions and
all imported identities are reused unchanged. The cyclotomic/resultant
methods are classical; no worldwide novelty claim is made.

Connection to Collatz: this proves a family case of the remaining integral
long-word exclusion. Coverage of all other positive words is unproved;
that coverage is needed for IntegralCycleWordExclusion and noNontrivialCycle.
Neither central Collatz obligation is closed by this module.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace CollatzConjecture.PrimePowerBlock

open Polynomial Finset BinaryAlphabet
open scoped BigOperators Nat

noncomputable def coeffPoly (n : ℕ) (v : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ range n, monomial i (v i)

theorem coeffPoly_coeff (n : ℕ) (v : ℕ → ℤ) (i : ℕ) :
    (coeffPoly n v).coeff i = if i<n then v i else 0 := by
  simp [coeffPoly, coeff_monomial, Finsupp.single_apply, eq_comm]

theorem coeffPoly_degree {n : ℕ} (hn : 0<n) (v : ℕ → ℤ) :
    (coeffPoly n v).natDegree < n := by
  have hd : (coeffPoly n v).natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeffPoly_coeff, ite_eq_right (by omega)]
  omega

noncomputable def modulus (p m : ℕ) : ℤ[X] :=
  ∑ j ∈ range p, (X : ℤ[X])^(j*m)

theorem modulus_eq_cyclotomic {p : ℕ} (hp : p.Prime) (r : ℕ) :
    modulus p (p^r) = cyclotomic (p^(r+1)) ℤ := by
  rw [cyclotomic_prime_pow_eq_geom_sum hp]
  unfold modulus
  apply sum_congr rfl
  intro j _
  rw [←pow_mul]
  congr 1
  exact Nat.mul_comm _ _

theorem modulus_degree {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (modulus p (p^r)).natDegree = p^r*(p-1) := by
  rw [modulus_eq_cyclotomic hp, natDegree_cyclotomic, Nat.totient_prime_pow_succ hp]

/-- Multiplication by the sparse geometric polynomial repeats one short block. -/
theorem repeated_coeff {m : ℕ} (hm : 0 < m) (p : ℕ) (v : ℕ → ℤ) (n : ℕ) :
    (modulus p m * coeffPoly m v).coeff n = if n<p*m then v (n%m) else 0 := by
  unfold modulus
  rw [sum_mul, finsetSum_coeff]
  by_cases hn : n<p*m
  · rw [ite_eq_left hn]
    have hq : n/m ∈ range p := mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr hn)
    rw [sum_eq_single (n/m)]
    · rw [coeff_X_pow_mul', ite_eq_left (Nat.div_mul_le_self n m), coeffPoly_coeff]
      have he : n-n/m*m=n%m := by simpa only [Nat.mul_comm] using (Nat.mod_def n m).symm
      rw [he, ite_eq_left (Nat.mod_lt n hm)]
    · intro j hj hjq
      rw [coeff_X_pow_mul', coeffPoly_coeff]
      by_cases hlo : j*m≤n
      · rw [ite_eq_left hlo]
        have hrem : ¬n-j*m < m := by
          intro hh
          have he := Nat.div_eq_of_lt_le hlo (by nlinarith [Nat.sub_add_cancel hlo] : n<(j+1)*m)
          exact hjq he.symm
        exact ite_eq_right hrem
      · exact ite_eq_right hlo
    · exact fun h => (h hq).elim
  · rw [ite_eq_right hn]
    apply sum_eq_zero
    intro j hj
    rw [coeff_X_pow_mul', coeffPoly_coeff]
    by_cases hlo : j*m≤n
    · rw [ite_eq_left hlo]
      have hmul := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (mem_range.mp hj))
      have hrem : ¬n-j*m < m := by intro hh; nlinarith [Nat.sub_add_cancel hlo]
      exact ite_eq_right hrem
    · exact ite_eq_right hlo

private theorem coeffPoly_delta {m : ℕ} (hm : 0 < m) :
    coeffPoly m (fun i => if i=0 then (1 : ℤ) else 0) = 1 := by
  ext n
  rw [coeffPoly_coeff, coeff_one]
  by_cases hn : n=0
  · subst n; simp [hm]
  · simp [hn]

theorem modulus_coeff_bound {m : ℕ} (hm : 0 < m) (p n : ℕ) :
    |(modulus p m).coeff n| ≤ 1 := by
  have he := repeated_coeff hm p (fun i => if i=0 then (1 : ℤ) else 0) n
  rw [coeffPoly_delta hm, mul_one] at he
  rw [he]
  split_ifs <;> norm_num

noncomputable def reducedProfile (p m : ℕ) (h : ℕ → ℕ) : ℤ[X] :=
  coeffPoly (m*(p-1)) (fun n => (2 : ℤ)^h n-2^h (m*(p-1)+n%m))

def TopMismatch (p m : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ n < m*(p-1), h n ≠ h (m*(p-1)+n%m)

theorem reducedProfile_degree {p m : ℕ} (hp : 2≤p) (hm : 0 < m) (h : ℕ → ℕ) :
    (reducedProfile p m h).natDegree < m*(p-1) := by
  apply coeffPoly_degree
  exact Nat.mul_pos hm (by omega)

theorem reducedProfile_ne_zero {p m : ℕ} {h : ℕ → ℕ} (hne : TopMismatch p m h) :
    reducedProfile p m h ≠ 0 := by
  obtain ⟨n, hn, hh⟩ := hne
  intro hz
  have hc := congrArg (fun P : ℤ[X] => P.coeff n) hz
  rw [reducedProfile, coeffPoly_coeff, ite_eq_left hn, coeff_zero] at hc
  have he : (2 : ℕ)^h n=2^h (m*(p-1)+n%m) := by exact_mod_cast sub_eq_zero.mp hc
  exact hh ((Nat.pow_right_inj (by decide : 1<(2 : ℕ))).mp he)

theorem reducedProfile_coeff_bound {H p m : ℕ} (h : ℕ → ℕ) (hh : ∀ n, h n≤H)
    (n : ℕ) : |(reducedProfile p m h).coeff n| ≤ (2 : ℤ)^H := by
  rw [reducedProfile, coeffPoly_coeff]
  split_ifs
  · have ha : (2 : ℤ)^h n≤2^H := pow_le_pow_right₀ (by norm_num) (hh n)
    have hb : (2 : ℤ)^h (m*(p-1)+n%m)≤2^H := pow_le_pow_right₀ (by norm_num) (hh _)
    exact abs_le.mpr ⟨by linarith [show (0 : ℤ)≤2^h n by positivity],
      by linarith [show (0 : ℤ)≤2^h (m*(p-1)+n%m) by positivity]⟩
  · simp

private theorem tail_mod {m d n : ℕ} (_hm : 0 < m) (hd : m∣d)
    (hn : d≤n) (hn' : n<d+m) : d+n%m=n := by
  have hsmall : n-d < m := by omega
  have he : n%m=n-d := by
    calc
      n%m=((n-d)+d)%m := by rw [Nat.sub_add_cancel hn]
      _ = (n-d)%m := by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
      _ = n-d := Nat.mod_eq_of_lt hsmall
  omega

theorem profile_decomposition {m p : ℕ} (hm : 0 < m) (hp : 0<p) (h : ℕ → ℕ) :
    coeffPoly (p*m) (fun n => (2 : ℤ)^h n) = reducedProfile p m h+
      modulus p m*coeffPoly m (fun i => (2 : ℤ)^h (m*(p-1)+i)) := by
  have hd : p*m=m*(p-1)+m := by have := Nat.sub_add_cancel (by omega : 1≤p); nlinarith
  ext n
  rw [coeff_add, repeated_coeff hm, reducedProfile, coeffPoly_coeff, coeffPoly_coeff]
  by_cases hn : n < m*(p-1)
  · simp only [ite_eq_left hn, ite_eq_left (by omega : n<p*m)]
    ring
  · simp only [ite_eq_right hn]
    by_cases hn' : n<p*m
    · simp only [ite_eq_left hn', zero_add]
      have he := tail_mod (m := m) (d := m*(p-1)) (n := n) hm
        (show m∣m*(p-1) from dvd_mul_right _ _) (by omega) (by omega)
      rw [he]
    · simp only [ite_eq_right hn', zero_add]

theorem norm_ne_zero {p : ℕ} (hp : p.Prime) (r : ℕ) (h : ℕ → ℕ)
    (hne : TopMismatch p (p^r) h) :
    (modulus p (p^r)).resultant (reducedProfile p (p^r) h) ≠ 0 := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hinj : Function.Injective f := Int.cast_injective
  have hP := reducedProfile_ne_zero hne
  have hmap : (reducedProfile p (p^r) h).map f ≠ 0 := by
    intro hz
    exact hP ((Polynomial.map_injective f hinj) (by simpa using hz))
  have hirr : Irreducible ((modulus p (p^r)).map f) := by
    rw [modulus_eq_cyclotomic hp, map_cyclotomic]
    exact Polynomial.cyclotomic.irreducible_rat (pow_pos hp.pos _)
  apply TwicePrimeCertificate.resultant_ne_zero_of_coprime
  refine (dvd_or_isCoprime _ _ hirr).resolve_left ?_
  intro hd
  have he := natDegree_le_of_dvd hd hmap
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, modulus_degree hp] at he
  exact (not_le_of_gt (reducedProfile_degree hp.two_le (pow_pos hp.pos r) h)) he

theorem norm_bound {p : ℕ} (hp : p.Prime) (r H : ℕ) (h : ℕ → ℕ)
    (hH : ∀ n, h n≤H) :
    ((modulus p (p^r)).resultant (reducedProfile p (p^r) h)).natAbs ≤
      (2*(p*p^r)*2^H)^(2*(p^r*(p-1))) := by
  let d := p^r*(p-1)
  let g := p*p^r
  have hm : 0<p^r := pow_pos hp.pos r
  have hd : (modulus p (p^r)).natDegree+
      (reducedProfile p (p^r) h).natDegree ≤ 2*d := by
    rw [modulus_degree hp]
    have hh := reducedProfile_degree hp.two_le hm h
    dsimp [d]
    omega
  have hc := TwicePrimeCertificate.resultant_natAbs_le_coefficient_bound
    (modulus p (p^r)) (reducedProfile p (p^r) h) (2*d) (2^H)
    Nat.one_le_two_pow
    (fun n => (modulus_coeff_bound hm p n).trans (by exact_mod_cast Nat.one_le_two_pow (n := H)))
    (fun n => by simpa using reducedProfile_coeff_bound h hH n) hd
  have hdg : d≤g := by
    have hh := Nat.mul_le_mul_left (p^r) (Nat.sub_le p 1)
    simpa only [d,g,Nat.mul_comm] using hh
  calc
    _ ≤ (2*d)!*(2^H)^(2*d) := hc
    _ ≤ (2*d)^(2*d)*(2^H)^(2*d) :=
      Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    _ = (2*d*2^H)^(2*d) := (mul_pow _ _ _).symm
    _ ≤ (2*g*2^H)^(2*d) := Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (2^H)]) _

private theorem geometric_add (A B m n : ℕ) :
    BlockUnit.geometric A B (m+n)=B^n*BlockUnit.geometric A B m+
      A^m*BlockUnit.geometric A B n := by
  induction n with
  | zero => simp [BlockUnit.geometric]
  | succ n ih =>
    rw [Nat.add_succ,BlockUnit.geometric,ih,BlockUnit.geometric,pow_succ,pow_add]
    ring

theorem geometric_mul (A B m p : ℕ) :
    BlockUnit.geometric A B (p*m)=
      BlockUnit.geometric (A^m) (B^m) p*BlockUnit.geometric A B m := by
  induction p with
  | zero => simp [BlockUnit.geometric]
  | succ p ih =>
    rw [Nat.succ_mul,geometric_add,ih,BlockUnit.geometric]
    rw [←pow_mul, Nat.mul_comm m p]
    ring

def factor (A B p m : ℕ) : ℕ := BlockUnit.geometric (A^m) (B^m) p

theorem factor_dvd_geometric (A B p m : ℕ) :
    factor A B p m ∣ BlockUnit.geometric A B (p*m) := by
  rw [geometric_mul]
  exact dvd_mul_right _ _

theorem coeffPoly_eval {R : Type*} [CommRing R] (n : ℕ) (h : ℕ → ℕ) (z : R) :
    (coeffPoly n (fun i => (2 : ℤ)^h i)).eval₂ (Int.castRingHom R) z =
      ∑ i ∈ range n, (2 : R)^h i*z^i := by
  simp only [coeffPoly,eval₂_finsetSum,eval₂_monomial]
  apply sum_congr rfl
  intro i _
  simp

theorem factor_modulus_zero {A B p m : ℕ} (_hm : 0 < m)
    (hCB : Nat.Coprime (factor A B p m) B)
    (z : ZMod (factor A B p m)) (hz : z*(B : ℕ)=(A : ℕ)) :
    (modulus p m).eval₂ (Int.castRingHom _) z = 0 := by
  let C := factor A B p m
  let R := ZMod C
  have hB : IsUnit (B : R) := (ZMod.isUnit_iff_coprime B C).mpr hCB.symm
  have hscale : ((A^m : ℕ) : R)=z^m*((B^m : ℕ) : R) := by
    simpa only [Nat.cast_pow,mul_pow] using congrArg (fun x : R => x^m) hz.symm
  have hh := BlockUnit.geometric_cast_mul (R := R) (A^m) (B^m) p (z^m) hscale
  have hc : (BlockUnit.geometric (A^m) (B^m) p : R)=0 :=
    (ZMod.natCast_eq_zero_iff C C).mpr (dvd_refl C)
  rw [hc,mul_zero] at hh
  have hsum : (∑ j ∈ range p, (z^m)^j)=0 := by
    have h0 : (((B^m : ℕ) : R)^p)*(∑ j ∈ range p, (z^m)^j)=0 := hh.symm
    apply ((hB.pow m).pow p).mul_right_eq_zero.mp
    simpa only [Nat.cast_pow] using h0
  simpa only [modulus,eval₂_finsetSum,eval₂_pow,eval₂_X,←pow_mul,Nat.mul_comm m] using hsum

theorem norm_annihilated {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (r : ℕ) (h : ℕ → ℕ) (z t : R)
    (hmod : (modulus p (p^r)).eval₂ (Int.castRingHom R) z=0)
    (hraw : t*∑ i ∈ range (p*p^r), (2 : R)^h i*z^i=0) :
    t*(((modulus p (p^r)).resultant (reducedProfile p (p^r) h) : ℤ) : R)=0 := by
  have he := congrArg (Polynomial.eval₂ (Int.castRingHom R) z)
    (profile_decomposition (pow_pos hp.pos r) hp.pos h)
  rw [coeffPoly_eval,eval₂_add,eval₂_mul,hmod,zero_mul,add_zero] at he
  have hred : t*(reducedProfile p (p^r) h).eval₂ (Int.castRingHom R) z=0 := by
    rw [←he]; exact hraw
  exact TwicePrimeCertificate.resultant_annihilator_pair
    (modulus p (p^r)) (reducedProfile p (p^r) h) (Int.castRingHom R) z t
    (Or.inl (by
      rw [modulus_degree hp]
      exact (Nat.mul_pos (pow_pos hp.pos r) (by have := hp.two_le; omega)).ne'))
    (by rw [hmod,mul_zero]) hred

private theorem natAbs_scalar {R : Type*} [CommRing R] (t : R) (c : ℤ)
    (hc : t*(c : R)=0) : t*(c.natAbs : R)=0 := by
  by_cases h : 0≤c
  · have he : (c.natAbs : ℤ)=c := by rw [Int.natCast_natAbs,abs_of_nonneg h]
    have he' := congrArg (fun a : ℤ => (a : R)) he
    rw [Int.cast_natCast] at he'
    rw [he']; exact hc
  · have he : (c.natAbs : ℤ) = -c := by rw [Int.natCast_natAbs,abs_of_nonpos (by omega)]
    have he' := congrArg (fun a : ℤ => (a : R)) he
    rw [Int.cast_natCast,Int.cast_neg] at he'
    rw [he',mul_neg,hc,neg_zero]

theorem actual_factor_dvd_den_mul_norm {p : ℕ} (hp : p.Prime) (r : ℕ)
    {H : ℕ} (u : List ℕ) {a : ℕ} (eps : ZMod (p*p^r) → ℕ)
    (ha : H<a) (hH : ∀i,eps i≤H) (hgap : 3^(u.length+1)<2^(u.sum+a)) :
    factor (2^(u.sum+a)) (3^(u.length+1)) p (p^r) ∣
      (cycleRoot (PrimeBlock.word u a eps)).den * wordNumerator (BlockUnit.base u a)*
        ((modulus p (p^r)).resultant (reducedProfile p (p^r) (PrimeBlock.height eps))).natAbs := by
  have : NeZero (p*p^r) := ⟨(Nat.mul_pos hp.pos (pow_pos hp.pos r)).ne'⟩
  let A := 2^(u.sum+a)
  let B := 3^(u.length+1)
  let C := factor A B p (p^r)
  let w := PrimeBlock.word u a eps
  have hd := TwicePrimeHeightActual.word_denominator_pos u eps ha hH hgap
  have hG : BlockUnit.geometric A B (p*p^r)∣cycleDenominatorNat w := by
    rw [TwicePrimeHeightActual.word_denominator_nat u eps ha hH]
    exact BlockUnit.geometric_dvd_pow_sub hgap.le _
  have hC := (factor_dvd_geometric A B p (p^r)).trans hG
  have hCB : Nat.Coprime C B :=
    ((cycleDenominatorNat_coprime_three w hd).of_dvd_right hC).symm.pow_right (u.length+1)
  apply TwicePrimeHeightActual.divisor_dvd_den_mul_annihilator u eps ha hH hgap C
    _ (factor_dvd_geometric A B p (p^r))
  intro z hz t ht
  apply natAbs_scalar
  apply norm_annihilated hp r (PrimeBlock.height eps) z t
    (factor_modulus_zero (pow_pos hp.pos r) hCB z hz)
  rw [TwicePrimeHeightActual.height_sum eps z]
  exact ht

theorem no_mismatch_has_period {p m : ℕ} (hp : 0<p) (hm : 0 < m)
    (eps : ZMod (p*m) → ℕ) (hno : ¬TopMismatch p m (PrimeBlock.height eps)) :
    ∀ i : ZMod (p*m), eps (i+(m : ZMod (p*m)))=eps i := by
  have : NeZero (p*m) := ⟨(Nat.mul_pos hp hm).ne'⟩
  have hd : p*m=m*(p-1)+m := by have := Nat.sub_add_cancel (by omega : 1≤p); nlinarith
  have hnorm (n : ℕ) (hn : n<p*m) :
      PrimeBlock.height eps n=PrimeBlock.height eps (m*(p-1)+n%m) := by
    by_cases hnd : n < m*(p-1)
    · by_contra he
      exact hno ⟨n,hnd,he⟩
    · rw [tail_mod hm (dvd_mul_right _ _) (by omega) (by omega)]
  intro i
  have hval : (i+(m : ZMod (p*m))).val=(i.val+m)%(p*m) := by
    simp [ZMod.val_add,ZMod.val_natCast,Nat.add_mod]
  have hgdiv : m∣p*m := ⟨p,by ring⟩
  have hmod : (i+(m : ZMod (p*m))).val%m=i.val%m := by
    rw [hval,Nat.mod_mod_of_dvd _ hgdiv]
    simp
  calc
    eps (i+(m : ZMod (p*m)))=PrimeBlock.height eps (i+(m : ZMod (p*m))).val := by simp [PrimeBlock.height]
    _ = PrimeBlock.height eps (m*(p-1)+(i+(m : ZMod (p*m))).val%m) := hnorm _ (ZMod.val_lt _)
    _ = PrimeBlock.height eps (m*(p-1)+i.val%m) := by rw [hmod]
    _ = PrimeBlock.height eps i.val := (hnorm _ i.val_lt).symm
    _ = eps i := by simp [PrimeBlock.height]

theorem mismatch_of_primitive {p m : ℕ} (hp : 2≤p) (hm : 0 < m)
    (u : List ℕ) (a : ℕ) (eps : ZMod (p*m) → ℕ)
    (hprim : PrimitiveRotations (PrimeBlock.word u a eps)) :
    TopMismatch p m (PrimeBlock.height eps) := by
  have : NeZero (p*m) := ⟨(Nat.mul_pos (by omega) hm).ne'⟩
  by_contra hno
  exact (TwicePrimeActual.mask_not_periodic_of_primitive u a eps hprim m hm
    (by nlinarith)) (no_mismatch_has_period (by omega) hm eps hno)

private theorem fourth_power_gt_of_loss_bound {A d g k W L b : ℕ}
    (hA : 0<A) (hW : W≤A^2) (hL : L≤k^(2*d)) (hsize : k^8≤A)
    (hdg : g+8≤3*d) (hraw : A^d<b*W*L) : A^g<b^4 := by
  have hL4 : L^4≤A^d := by
    calc
      L^4≤(k^(2*d))^4 := Nat.pow_le_pow_left hL 4
      _ = (k^8)^d := by rw [←pow_mul,←pow_mul]; congr 1; ring
      _ ≤ A^d := Nat.pow_le_pow_left hsize d
  have hW4 : W^4≤A^8 := by
    calc
      W^4≤(A^2)^4 := Nat.pow_le_pow_left hW 4
      _ = A^8 := by rw [←pow_mul]
  by_contra! hb
  have hlo : A^(4*d)<b^4*W^4*L^4 := by
    calc
      A^(4*d)=(A^d)^4 := by rw [←pow_mul]; congr 1; ring
      _ < (b*W*L)^4 := Nat.pow_lt_pow_left hraw (by decide)
      _ = _ := by rw [mul_pow,mul_pow]
  have hhi : b^4*W^4*L^4≤A^(4*d) := by
    calc
      _ ≤ A^g*A^8*A^d := Nat.mul_le_mul (Nat.mul_le_mul hb hW4) hL4
      _ = A^(g+8+d) := by rw [pow_add,pow_add]
      _ ≤ A^(4*d) := Nat.pow_le_pow_right hA (by omega)
  exact (not_lt_of_ge hhi) hlo

/-- An actual prime-power block root has an exponentially large denominator.
All nonvanishing and nonunit-cancellation estimates are derived internally. -/
theorem denominator_fourth_power_exp_bound {p r H : ℕ} (hp : p.Prime)
    (hp3 : 3≤p) (hr : 0<r) {u : List ℕ} {a : ℕ}
    {eps : ZMod (p*p^r) → ℕ} (hu : ∀t∈u,0<t)
    (ha : H<a) (hH : ∀i,eps i≤H)
    (hne : TopMismatch p (p^r) (PrimeBlock.height eps))
    (hgap : 3^(u.length+1)<2^(u.sum+a))
    (hsize : (2*(p*p^r)*2^H)^8≤2^(u.sum+a)) :
    2^((p*p^r)*(u.sum+a))<(cycleRoot (PrimeBlock.word u a eps)).den^4 := by
  let A := 2^(u.sum+a)
  let B := 3^(u.length+1)
  let m := p^r
  let d := m*(p-1)
  let g := p*m
  let W := wordNumerator (BlockUnit.base u a)
  let L := ((modulus p m).resultant (reducedProfile p m (PrimeBlock.height eps))).natAbs
  let b := (cycleRoot (PrimeBlock.word u a eps)).den
  have hLpos : 0<L := Int.natAbs_pos.mpr (norm_ne_zero hp r (PrimeBlock.height eps) hne)
  have hWpos : 0<W := wordNumerator_pos (by simp [BlockUnit.base])
  have hbpos : 0<b := (cycleRoot (PrimeBlock.word u a eps)).den_pos
  have hdiv := actual_factor_dvd_den_mul_norm hp r u eps ha hH hgap
  have htop : A^d<factor A B p m := by
    have hh := BlockUnit.geometric_gt_pow (pow_pos (by positivity : 0<A) m)
      (pow_pos (by positivity : 0<B) m) hp.two_le
    simpa only [factor,←pow_mul] using hh
  have hraw : A^d<b*W*L :=
    htop.trans_le (Nat.le_of_dvd (by positivity) hdiv)
  have hm3 : 3 ≤ m := by
    have hh := Nat.pow_le_pow_right hp.pos (show 1≤r by omega)
    simp only [pow_one] at hh
    exact hp3.trans hh
  have hdim : g+8≤3*d := by
    have hdim0 : 2*m≤d := by
      have hh := Nat.mul_le_mul_left m (show 2≤p-1 by omega)
      simpa only [Nat.mul_comm] using hh
    have hgm : g=d+m := by
      have hh := Nat.sub_add_cancel (show 1≤p by omega)
      dsimp [g,d]
      nlinarith
    omega
  have hLbound := norm_bound hp r H (PrimeBlock.height eps) (fun j => hH (j : ZMod (p*p^r)))
  have hout := fourth_power_gt_of_loss_bound (by positivity : 0<A)
    (DyadicBlock.base_numerator_lt_square hu (by omega) hgap).le hLbound hsize hdim hraw
  simpa only [A,g,m,b,←pow_mul,Nat.mul_comm (u.sum+a)] using hout

theorem denominator_bound_of_primitive_word {p r H : ℕ} (hp : p.Prime)
    (hp3 : 3≤p) (hr : 0<r) {u : List ℕ} {a : ℕ}
    {eps : ZMod (p*p^r) → ℕ} (hu : ∀t∈u,0<t)
    (ha : H<a) (hH : ∀i,eps i≤H)
    (hprim : PrimitiveRotations (PrimeBlock.word u a eps))
    (hgap : 3^(u.length+1)<2^(u.sum+a))
    (hsize : (2*(p*p^r)*2^H)^8≤2^(u.sum+a)) :
    2^((p*p^r)*(u.sum+a))<(cycleRoot (PrimeBlock.word u a eps)).den^4 :=
  denominator_fourth_power_exp_bound hp hp3 hr hu ha hH
    (mismatch_of_primitive hp.two_le (pow_pos hp.pos r) u a eps hprim) hgap hsize

theorem no_integral_root {p r H : ℕ} (hp : p.Prime) (hp3 : 3≤p) (hr : 0<r)
    {u : List ℕ} {a : ℕ} {eps : ZMod (p*p^r) → ℕ} (hu : ∀t∈u,0<t)
    (ha : H<a) (hH : ∀i,eps i≤H)
    (hne : TopMismatch p (p^r) (PrimeBlock.height eps))
    (hgap : 3^(u.length+1)<2^(u.sum+a))
    (hsize : (2*(p*p^r)*2^H)^8≤2^(u.sum+a)) :
    (cycleRoot (PrimeBlock.word u a eps)).den≠1 := by
  have hh := denominator_fourth_power_exp_bound hp hp3 hr hu ha hH hne hgap hsize
  intro he
  rw [he,one_pow] at hh
  have := Nat.one_le_two_pow (n := (p*p^r)*(u.sum+a))
  omega

/-- A hypothetical closed actual positive trajectory supplies contraction;
the caller supplies no analytic or arithmetic-exclusion hypothesis. -/
theorem no_affine_cycle {p r H : ℕ} (hp : p.Prime) (hp3 : 3≤p) (hr : 0<r)
    {u : List ℕ} {a : ℕ} {eps : ZMod (p*p^r) → ℕ} (hu : ∀t∈u,0<t)
    (ha : H<a) (hH : ∀i,eps i≤H)
    (hne : TopMismatch p (p^r) (PrimeBlock.height eps))
    (hsize : (2*(p*p^r)*2^H)^8≤2^(u.sum+a)) (x : ℕ) :
    ¬AffineWord (PrimeBlock.word u a eps) x x := by
  intro hloop
  have hw : PrimeBlock.word u a eps≠[] := by
    intro he
    have hl := PrimeBlock.word_length u a eps
    rw [he,List.length_nil] at hl
    have hp0 := Nat.mul_pos hp.pos (pow_pos hp.pos r)
    have hx := Nat.mul_pos hp0 (show 0<u.length+1 by omega)
    omega
  have hd := cycleDenominator_pos_of_affineWord hw hloop
  rw [DyadicBlock.word_cycleDenominator u eps ha hH] at hd
  have hpow : (3^(u.length+1) : ℕ)^(p*p^r)<(2^(u.sum+a))^(p*p^r) := by
    exact_mod_cast sub_pos.mp hd
  have hgap : 3^(u.length+1)<2^(u.sum+a) := by
    by_contra! hh
    exact (not_le_of_gt hpow) (Nat.pow_le_pow_left hh (p*p^r))
  have hn := no_integral_root hp hp3 hr hu ha hH hne hgap hsize
  have he := cycleRoot_of_affineWord hw hloop
  apply hn
  rw [he]
  simp

theorem no_affine_cycle_of_primitive {p r H : ℕ} (hp : p.Prime) (hp3 : 3≤p) (hr : 0<r)
    {u : List ℕ} {a : ℕ} {eps : ZMod (p*p^r) → ℕ} (hu : ∀t∈u,0<t)
    (ha : H<a) (hH : ∀i,eps i≤H)
    (hprim : PrimitiveRotations (PrimeBlock.word u a eps))
    (hsize : (2*(p*p^r)*2^H)^8≤2^(u.sum+a)) (x : ℕ) :
    ¬AffineWord (PrimeBlock.word u a eps) x x :=
  no_affine_cycle hp hp3 hr hu ha hH
    (mismatch_of_primitive hp.two_le (pow_pos hp.pos r) u a eps hprim) hsize x

/-! A dense height-three control; this is not a finite period frontier. -/

def sampleHeight (i : ZMod 9) : ℕ := [0,0,0,3,3,0,3,0,3].getD i.val 0

def samplePrefix : List ℕ := List.replicate 11 1++List.replicate 22 2

def sampleWord : List ℕ := PrimeBlock.word samplePrefix 5 sampleHeight

theorem sampleHeight_bound : ∀ i : ZMod 9, sampleHeight i≤3 := by decide

theorem sample_mismatch : TopMismatch 3 (3^1) (PrimeBlock.height sampleHeight) := by
  exact ⟨0,by decide,by decide⟩

theorem sample_dimensions : sampleWord.length=306 ∧ sampleWord.sum=540 := by decide

set_option exponentiation.threshold 1024 in
theorem sample_denominator_bound : 2^540<(cycleRoot sampleWord).den^4 := by
  exact denominator_fourth_power_exp_bound (p := 3) (r := 1) (H := 3)
      (by decide) (by decide) (by decide) (u := samplePrefix) (a := 5)
      (by simp [samplePrefix]) (by decide) sampleHeight_bound sample_mismatch
      (by norm_num [samplePrefix]) (by norm_num [samplePrefix])

theorem sample_no_affine_cycle (x : ℕ) : ¬AffineWord sampleWord x x := by
  exact no_affine_cycle (p := 3) (r := 1) (H := 3)
    (by decide) (by decide) (by decide) (u := samplePrefix) (a := 5)
    (by simp [samplePrefix]) (by decide) sampleHeight_bound sample_mismatch
    (by norm_num [samplePrefix]) x

/-- The integer norm loss cannot be discarded in the actual cancellation. -/
def nonunitWord : List ℕ := PrimeBlock.word [] 9 sampleHeight

theorem sample_missing_nineteen :
    19∣factor (2^9) (3^1) 3 3 ∧
      ¬19∣(cycleRoot nonunitWord).den*wordNumerator (BlockUnit.base [] 9) := by
  rw [show nonunitWord = [9,9,12,9,6,12,6,12,6] from by decide]
  norm_num [cycleRoot, cycleDenominator, wordNumerator, BlockUnit.base,
    factor, BlockUnit.geometric]

theorem sample_nonunit_loss_necessary :
    ¬factor (2^9) (3^1) 3 3 ∣
      (cycleRoot nonunitWord).den*wordNumerator (BlockUnit.base [] 9) := by
  intro h
  exact sample_missing_nineteen.2 (sample_missing_nineteen.1.trans h)

end CollatzConjecture.PrimePowerBlock

#print axioms CollatzConjecture.PrimePowerBlock.norm_ne_zero
#print axioms CollatzConjecture.PrimePowerBlock.norm_bound
#print axioms CollatzConjecture.PrimePowerBlock.actual_factor_dvd_den_mul_norm
#print axioms CollatzConjecture.PrimePowerBlock.denominator_bound_of_primitive_word
#print axioms CollatzConjecture.PrimePowerBlock.no_affine_cycle_of_primitive
#print axioms CollatzConjecture.PrimePowerBlock.sample_no_affine_cycle
#print axioms CollatzConjecture.PrimePowerBlock.sample_nonunit_loss_necessary

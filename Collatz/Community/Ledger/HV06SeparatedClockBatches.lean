import Collatz.Ledger.CycleFormula
import Mathlib.NumberTheory.Padics.PadicNorm

/-! Supporting lemmas for the existing HV06 research on positive first-hit branches. The input
`BridgeSubspace.SubspaceInput` is a specialization of Schlickewei’s p-adic Subspace Theorem.
The actual-word product bound and finite ternary-valuation separation are unconditional. -/

/-! Equal-slope alignments of accelerated odd-gap words. A shared block records
only its duration and number of odds. The interior of that block may vary
between distinct realizations of the same skeleton. -/

namespace CollatzConjecture.EqualSlopeSkeleton

inductive Block where
  | shared (duration odds : ℕ)
  | bridge (left right : List ℕ)

def Block.duration : Block → ℕ
  | .shared s _ => s
  | .bridge u _ => u.sum

def Block.odds : Block → ℕ
  | .shared _ j => j
  | .bridge u _ => u.length

def Block.defect : Block → ℤ
  | .shared _ _ => 0
  | .bridge u v => (wordNumerator u : ℤ) - wordNumerator v

inductive Block.Fits : Block → List ℕ → List ℕ → Prop where
  | shared (w : List ℕ) : Block.Fits (.shared w.sum w.length) w w
  | bridge (u v : List ℕ) (hs : u.sum = v.sum) (hj : u.length = v.length) :
      Block.Fits (.bridge u v) u v

inductive Fits : List Block → List ℕ → List ℕ → Prop where
  | nil : Fits [] [] []
  | cons {b bs u v w z} : b.Fits u v → Fits bs w z →
      Fits (b :: bs) (u ++ w) (v ++ z)

def duration : List Block → ℕ
  | [] => 0
  | b :: bs => b.duration + duration bs

def odds : List Block → ℕ
  | [] => 0
  | b :: bs => b.odds + odds bs

def defect : List Block → ℤ
  | [] => 0
  | b :: bs => 3 ^ odds bs * b.defect + 2 ^ b.duration * defect bs

private theorem Block.Fits.invariants {b : Block} {u v : List ℕ} (h : b.Fits u v) :
    u.sum = b.duration ∧ v.sum = b.duration ∧ u.length = b.odds ∧
    v.length = b.odds ∧ (wordNumerator u : ℤ) - wordNumerator v = b.defect := by
  cases h with
  | shared => simp [Block.duration,Block.odds,Block.defect]
  | bridge u v hs hj => simp [Block.duration,Block.odds,Block.defect,hs,hj]

/-- The numerator difference depends only on matched-block clocks and counts
and the fixed bridges, even when every matched word varies. -/
theorem Fits.invariants {bs : List Block} {u v : List ℕ} (h : Fits bs u v) :
    u.sum = duration bs ∧ v.sum = duration bs ∧ u.length = odds bs ∧
    v.length = odds bs ∧ (wordNumerator u : ℤ) - wordNumerator v = defect bs := by
  induction h with
  | nil => simp [duration,odds,defect,wordNumerator]
  | @cons b bs u v w z h1 _ ih =>
    obtain ⟨hu,hv,huj,hvj,hb⟩ := h1.invariants
    obtain ⟨hw,hz,hwj,hzj,ht⟩ := ih
    simp only [List.sum_append,List.length_append,duration,odds,hu,hv,hw,hz,huj,hvj,hwj,hzj,
      true_and,wordNumerator_append,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,defect]
    rw [← hb, ← ht]
    ring

/-- The affine law holds at the actual integer endpoints. -/
theorem actual_difference {bs : List Block} {u v : List ℕ} {x y z t : ℕ}
    (h : Fits bs u v) (hu : AffineWord u x z) (hv : AffineWord v y t) :
    (2 : ℤ) ^ duration bs * ((z : ℤ) - t) =
      3 ^ odds bs * ((x : ℤ) - y) + defect bs := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h.invariants
  have a : (2:ℤ)^u.sum*z = 3^u.length*x + wordNumerator u := by exact_mod_cast affineWord_formula hu
  have b : (2:ℤ)^v.sum*t = 3^v.length*y + wordNumerator v := by exact_mod_cast affineWord_formula hv
  rw [h1,h3] at a
  rw [h2,h4] at b
  linear_combination a - b + h5

/-- All input and output differences for a single skeleton lie on a single
primitive integer lattice line, with the same integer multiplier on both axes. -/
theorem difference_lattice {bs : List Block} {d e d' e' : ℤ}
    (h : 2 ^ duration bs * e = 3 ^ odds bs * d + defect bs)
    (h' : 2 ^ duration bs * e' = 3 ^ odds bs * d' + defect bs) :
    ∃ k : ℤ, d - d' = 2 ^ duration bs * k ∧ e - e' = 3 ^ odds bs * k := by
  have hh : (2:ℤ)^duration bs*(e-e')=3^odds bs*(d-d') := by linear_combination h-h'
  have hco : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  have hd : (2:ℤ)^duration bs ∣ d-d' := hco.pow_left.pow_right.dvd_of_dvd_mul_left ⟨_,hh.symm⟩
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,hk,?_⟩
  apply mul_left_cancel₀ (a := (2:ℤ)^duration bs) (by positivity)
  rw [hh,hk]
  ring

theorem unique_difference_in_window {bs : List Block} {d e d' e' : ℤ}
    (h : 2 ^ duration bs * e = 3 ^ odds bs * d + defect bs)
    (h' : 2 ^ duration bs * e' = 3 ^ odds bs * d' + defect bs)
    (hs : (d-d').natAbs < 2^duration bs ∨ (e-e').natAbs < 3^odds bs) :
    d = d' ∧ e = e' := by
  obtain ⟨k,hk,he⟩ := difference_lattice h h'
  have hzero : k=0 := by
    rcases hs with hl|hl
    · rw [hk,Int.natAbs_mul,Int.natAbs_pow] at hl
      change 2^duration bs*k.natAbs < 2^duration bs at hl
      by_contra hk
      have h1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
      have hle := Nat.mul_le_mul_left (2^duration bs) h1
      omega
    · rw [he,Int.natAbs_mul,Int.natAbs_pow] at hl
      change 3^odds bs*k.natAbs < 3^odds bs at hl
      by_contra hk
      have h1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
      have hle := Nat.mul_le_mul_left (3^odds bs) h1
      omega
  subst k
  simp at hk he
  omega

/-- The terminal and initial offset congruences include the fixed bridge
defects, with no averaging over the odd count. -/
theorem actual_difference_congruences {bs : List Block} {u v : List ℕ} {x y z t : ℕ}
    (h : Fits bs u v) (hu : AffineWord u x z) (hv : AffineWord v y t) :
    ((2:ℤ)^duration bs * ((z:ℤ)-t)) ≡ defect bs [ZMOD (3:ℤ)^odds bs] ∧
    ((3:ℤ)^odds bs * ((x:ℤ)-y)) ≡ -defect bs [ZMOD (2:ℤ)^duration bs] := by
  have hf := actual_difference h hu hv
  constructor
  · rw [Int.modEq_iff_dvd]
    refine ⟨-((x:ℤ)-y),?_⟩
    linear_combination -hf
  · rw [Int.modEq_iff_dvd]
    refine ⟨-((z:ℤ)-t),?_⟩
    linear_combination hf

end CollatzConjecture.EqualSlopeSkeleton

namespace CollatzConjecture.EqualSlopeDefect

/-- Bounding the numerator uses only total duration and odd count. -/
theorem numerator_le (w : List ℕ) :
    wordNumerator w ≤ 3 ^ w.length * 2 ^ w.sum := by
  induction w with
  | nil => simp [wordNumerator]
  | cons a w ih =>
    have hab : 1 ≤ (2:ℕ)^(a+w.sum) := Nat.one_le_pow _ _ (by decide)
    have hs : 3^w.length ≤ 3^w.length * 2^(a+w.sum) := Nat.le_mul_of_pos_right _ hab
    simp only [wordNumerator,List.length_cons,List.sum_cons,pow_succ]
    calc
      _ ≤ 3 ^ w.length + 2 ^ a * (3 ^ w.length * 2 ^ w.sum) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
      _ ≤ 3 ^ w.length * 2 ^ (a+w.sum) + 2 ^ a * (3 ^ w.length * 2 ^ w.sum) :=
        Nat.add_le_add_right hs _
      _ ≤ _ := by rw [pow_add]; nlinarith only [Nat.zero_le (2 ^ a * 2 ^ w.sum * 3 ^ w.length)]

/-- For equal slopes the signed numerator defect of a short bridge is small
even when its internal path is arbitrary. -/
theorem signed_defect_le (u v : List ℕ) (hs : u.sum = v.sum) (hj : u.length = v.length) :
    |(wordNumerator u : ℤ) - wordNumerator v| ≤ (3:ℤ)^u.length * 2^u.sum := by
  have h := numerator_le u
  have g := numerator_le v
  rw [← hs, ← hj] at g
  have h' : (wordNumerator u : ℤ) ≤ (3:ℤ)^u.length * 2^u.sum := by exact_mod_cast h
  have g' : (wordNumerator v : ℤ) ≤ (3:ℤ)^u.length * 2^u.sum := by exact_mod_cast g
  exact abs_le.mpr ⟨by linarith [show (0:ℤ) ≤ wordNumerator u by positivity],
    by linarith [show (0:ℤ) ≤ wordNumerator v by positivity]⟩

theorem signed_defect_le_six_pow (u v : List ℕ) (hs : u.sum = v.sum) (hj : u.length = v.length)
    (hpos : u.length ≤ u.sum) :
    |(wordNumerator u : ℤ) - wordNumerator v| ≤ (6:ℤ)^u.sum := by
  apply (signed_defect_le u v hs hj).trans
  calc
    (3:ℤ)^u.length * 2^u.sum ≤ (3:ℤ)^u.sum * 2^u.sum :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hpos) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

end CollatzConjecture.EqualSlopeDefect

/-! The three local products from the finite-dimensional p-adic Subspace
Theorem in the equal-slope alignment calculation. Each term carries its actual
integer coefficient. The dyadic factor for the distinguished coordinate is
evaluated at the sum of all coordinates. -/

namespace CollatzConjecture.BridgeSProduct

private theorem scaled_norm_le_one (p n : ℕ) [Fact p.Prime] {z : ℤ}
    (h : (p : ℤ)^n ∣ z) :
    (p : ℚ)^n * padicNorm p z ≤ 1 := by
  have hdiv : ((p^n : ℕ) : ℤ) ∣ z := by exact_mod_cast h
  have hn := padicNorm.dvd_iff_norm_le.mp hdiv
  have hp : 0 < (p:ℚ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  rw [zpow_neg,zpow_natCast] at hn
  calc
    _ ≤ (p:ℚ)^n * ((p:ℚ)^n)⁻¹ := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

private theorem norm_bound {u c : ℤ} {t s : ℕ}
    (hu : u = 2^t * 3^s * c) :
    |(u : ℚ)| * padicNorm 2 u * padicNorm 3 u ≤ |(c : ℚ)| := by
  have h2 := scaled_norm_le_one 2 t (z:=u) ⟨3^s*c,by rw [hu]; ring⟩
  have h3 := scaled_norm_le_one 3 s (z:=u) ⟨2^t*c,by rw [hu]; ring⟩
  have he : |(u:ℚ)| = 2^t*3^s*|(c:ℚ)| := by
    rw [hu]
    push_cast
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℚ)^t),
      abs_of_nonneg (by positivity : 0 ≤ (3:ℚ)^s)]
  rw [he]
  calc
    _ = |(c:ℚ)| * ((2:ℚ)^t * padicNorm 2 u) * ((3:ℚ)^s * padicNorm 3 u) := by ring
    _ ≤ |(c:ℚ)| * 1 * 1 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      · exact h3
      · exact mul_nonneg (by positivity) (padicNorm.nonneg _)
      · positivity
    _ = _ := by ring

/-- The distinguished dyadic form is the sum of the coordinates, the other
forms are coordinate projections. The exact product bound holds for any
finite collection of bridge defects, even if some vanish. -/
theorem local_forms_product {ι : Type*} (I : Finset ι) (u c : ι → ℤ) (t s : ι → ℕ)
    (J T : ℕ) (d₀ dT u₀ : ℤ) (h₀ : u₀ = 3^J*d₀)
    (hu : ∀ i ∈ I, u i = 2^(t i)*3^(s i)*c i)
    (ht : u₀ + ∑ i ∈ I, u i = 2^T*dT) :
    (|(u₀:ℚ)| * ∏ i ∈ I, |(u i:ℚ)|) *
      (padicNorm 3 u₀ * ∏ i ∈ I, padicNorm 3 (u i)) *
      (padicNorm 2 ((u₀ + ∑ i ∈ I, u i : ℤ):ℚ) * ∏ i ∈ I, padicNorm 2 (u i))
      ≤ |(d₀:ℚ)| / 2^T * ∏ i ∈ I, |(c i:ℚ)| := by
  let v : ℤ := u₀ + ∑ i ∈ I, u i
  have h3 := scaled_norm_le_one 3 J (z:=u₀) ⟨d₀,h₀⟩
  have h2 := scaled_norm_le_one 2 T (z:=v) ⟨dT,ht⟩
  have hv : padicNorm 2 v ≤ 1 / (2:ℚ)^T :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [Nat.cast_ofNat, mul_comm] using h2)
  have hwide : |(u₀:ℚ)| = 3^J * |(d₀:ℚ)| := by
    rw [h₀]
    push_cast
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (3:ℚ)^J)]
  have hbase : |(u₀:ℚ)| * padicNorm 3 u₀ * padicNorm 2 v ≤ |(d₀:ℚ)| / 2^T := by
    rw [hwide]
    calc
      _ = |(d₀:ℚ)| * ((3:ℚ)^J * padicNorm 3 u₀) * padicNorm 2 v := by ring
      _ ≤ |(d₀:ℚ)| * 1 * (1 / 2^T) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        · exact hv
        · exact padicNorm.nonneg _
        · positivity
      _ = _ := by ring
  have hprod := Finset.prod_le_prod₀
    (fun i (_ : i ∈ I) => mul_nonneg (mul_nonneg (abs_nonneg (u i:ℚ)) (padicNorm.nonneg _))
      (padicNorm.nonneg (p:=3) _))
    (fun i (hi : i ∈ I) => norm_bound (hu i hi))
  change (_ * _) * (_ * _) * (padicNorm 2 v * _) ≤ _
  calc
    _ = (|(u₀:ℚ)| * padicNorm 3 u₀ * padicNorm 2 v) *
      ∏ i ∈ I, (|(u i:ℚ)| * padicNorm 2 (u i) * padicNorm 3 (u i)) := by
        rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
        ring
    _ ≤ _ := mul_le_mul hbase hprod
      (Finset.prod_nonneg (fun i _ => mul_nonneg (mul_nonneg (abs_nonneg _) (padicNorm.nonneg _))
        (padicNorm.nonneg _))) (by positivity)

end CollatzConjecture.BridgeSProduct

namespace CollatzConjecture.EqualSlopeSkeleton

/-- A retained bridge contributes its signed defect with a binary prefix
multiplier and a ternary suffix multiplier. -/
structure WeightedDefect where
  prefixClock : ℕ
  suffixOdds : ℕ
  coeff : ℤ
deriving DecidableEq

def WeightedDefect.value (e : WeightedDefect) : ℤ :=
  2^e.prefixClock * 3^e.suffixOdds * e.coeff

def WeightedDefect.shift (t : ℕ) (e : WeightedDefect) : WeightedDefect :=
  {e with prefixClock := t + e.prefixClock}

private theorem value_shift (t : ℕ) (e : WeightedDefect) :
    (e.shift t).value = 2^t * e.value := by
  simp only [WeightedDefect.value,WeightedDefect.shift,pow_add]
  ring

/-- All zero defects, including shared runs, are stripped before the
Subspace-Theorem coordinates are formed. -/
def weightedDefects : List Block → List WeightedDefect
  | [] => []
  | b :: bs =>
    let tail := (weightedDefects bs).map (WeightedDefect.shift b.duration)
    if b.defect = 0 then tail else ⟨0,odds bs,b.defect⟩ :: tail

theorem weightedDefects_coeff_ne_zero {bs : List Block} {e : WeightedDefect}
    (he : e ∈ weightedDefects bs) : e.coeff ≠ 0 := by
  induction bs generalizing e with
  | nil => simp [weightedDefects] at he
  | cons b bs ih =>
    simp only [weightedDefects] at he
    split at he
    · obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
      exact ih (e:=e') he'
    · rcases List.mem_cons.mp he with rfl|he
      · assumption
      · obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
        exact ih (e:=e') he'

/-- Exact expansion of the integer defect without the individual shared
words or their affine numerators. -/
theorem weightedDefects_sum (bs : List Block) :
    ((weightedDefects bs).map WeightedDefect.value).sum = defect bs := by
  induction bs with
  | nil => simp [weightedDefects,defect]
  | cons b bs ih =>
    have ht : (((weightedDefects bs).map (WeightedDefect.shift b.duration)).map
        WeightedDefect.value).sum = 2^b.duration*defect bs := by
      simp only [List.map_map,Function.comp_def,value_shift,List.sum_map_mul_left,ih]
    simp only [weightedDefects,defect]
    split
    next h => rw [ht,h,mul_zero,zero_add]
    next _ => simp only [List.map_cons,List.sum_cons,ht,WeightedDefect.value,pow_zero,one_mul]

private theorem sum_indexed (es : List WeightedDefect) :
    (∑ i : Fin es.length, (es.get i).value) = (es.map WeightedDefect.value).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (WeightedDefect.value ∘ es.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- The weighted bridge expansion and the cleared integer endpoint law for
every actual accelerated trajectory pair fitting a common skeleton. -/
theorem actual_three_place_identity {bs : List Block} {u v : List ℕ} {x y z w : ℕ}
    (h : Fits bs u v) (hu : AffineWord u x z) (hv : AffineWord v y w) :
    (3:ℤ)^odds bs * ((x:ℤ)-y) +
      (∑ i : Fin (weightedDefects bs).length, ((weightedDefects bs).get i).value)
      = 2^duration bs * ((z:ℤ)-w) := by
  rw [sum_indexed,weightedDefects_sum]
  exact (actual_difference h hu hv).symm

/-- The archimedean and ternary forms are the coordinates and the first
dyadic form is their sum. Their product is bounded by the actual input
difference, the dyadic clock gain, and the bridge coefficients. -/
theorem actual_local_forms_product {bs : List Block} {u v : List ℕ} {x y z w : ℕ}
    (h : Fits bs u v) (hu : AffineWord u x z) (hv : AffineWord v y w) :
    let es := weightedDefects bs
    let a := (3:ℤ)^odds bs * ((x:ℤ)-y)
    let b := fun i : Fin es.length => (es.get i).value
    (|(a:ℚ)| * ∏ i, |(b i : ℚ)|) *
      (padicNorm 3 a * ∏ i, padicNorm 3 (b i)) *
      (padicNorm 2 ((a+∑ i, b i : ℤ):ℚ) * ∏ i, padicNorm 2 (b i)) ≤
    |(((x:ℤ)-y : ℤ):ℚ)| / 2^duration bs * ∏ i : Fin es.length, |((es.get i).coeff:ℚ)| := by
  dsimp only
  apply BridgeSProduct.local_forms_product (t:=fun i => ((weightedDefects bs).get i).prefixClock)
    (s:=fun i => ((weightedDefects bs).get i).suffixOdds) (J:=odds bs) (dT:=(z:ℤ)-w)
  · rfl
  · exact fun _ _ => rfl
  · exact actual_three_place_identity h hu hv

end CollatzConjecture.EqualSlopeSkeleton

/-! Separation of ternary valuations and rational hyperplanes.
Rational hyperplanes can be represented by integral normals after clearing denominators. -/
namespace CollatzConjecture.EqualSlopeBridgeIndependence

open Filter

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Coordinates are listed in increasing order of ternary valuation.
A gap bigger than every coefficient valuation gives the dot product a
unique term of minimum ternary valuation. -/
theorem dot_ne_zero_of_valuation_gaps (x c : ι → ℤ) (B : ℕ)
    (hx : ∀ i, x i ≠ 0) (hc : ∃ i, c i ≠ 0)
    (hb : ∀ i, padicValInt 3 (c i) ≤ B)
    (hg : ∀ i j, i < j → padicValInt 3 (x i) + B < padicValInt 3 (x j)) :
    ∑ i, c i * x i ≠ 0 := by
  classical
  let W := Finset.univ.filter (fun i => c i ≠ 0)
  obtain ⟨k,hk⟩ := hc
  have hW : W.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let i := W.min' hW
  have hi : c i ≠ 0 := (Finset.mem_filter.mp (W.min'_mem hW)).2
  let m := padicValInt 3 (c i * x i) + 1
  have hm : m = padicValInt 3 (c i) + padicValInt 3 (x i) + 1 := by
    dsimp [m]
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [padicValInt.mul hi (hx i)]
  have hrest : (3 : ℤ)^m ∣ ∑ j ∈ Finset.univ.erase i, c j * x j := by
    apply Finset.dvd_sum
    intro j hj
    by_cases hj0 : c j = 0
    · simp [hj0]
    have hjW : j ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
    have hij : i < j := lt_of_le_of_ne (W.min'_le j hjW) (Finset.mem_erase.mp hj).1.symm
    have hgap := hg i j hij
    have hbi := hb i
    have hmj : m ≤ padicValInt 3 (x j) := by omega
    apply dvd_mul_of_dvd_right _ _
    exact (padicValInt_dvd_iff_of_ne_one (p := 3) (by decide) m (x j)).2 (Or.inr hmj)
  intro h
  have he := Finset.sum_erase_add Finset.univ (fun j => c j * x j) (Finset.mem_univ i)
  rw [h] at he
  have hcdiv : (3 : ℤ)^m ∣ c i * x i := by
    have he' : c i * x i = -(∑ j ∈ Finset.univ.erase i, c j * x j) := by linarith
    rwa [he', dvd_neg]
  rcases (padicValInt_dvd_iff_of_ne_one (p := 3) (by decide) m (c i * x i)).mp hcdiv with hz | hle
  · exact mul_ne_zero hi (hx i) hz
  · dsimp [m] at hle
    omega

/-- Along any sequence of nonzero-coordinate vectors with diverging gaps,
every fixed finite family of nonzero integral linear forms is eventually nonzero. -/
theorem eventually_avoids_hyperplanes (v : ℕ → ι → ℤ)
    (hv : ∀ᶠ n in atTop, ∀ i, v n i ≠ 0)
    (hg : ∀ B : ℕ, ∀ᶠ n in atTop, ∀ i j, i < j →
      padicValInt 3 (v n i) + B < padicValInt 3 (v n j))
    (F : Finset (ι → ℤ)) (hF : ∀ c ∈ F, ∃ i, c i ≠ 0) :
    ∀ᶠ n in atTop, ∀ c ∈ F, ∑ i, c i * v n i ≠ 0 := by
  classical
  apply F.eventually_all.mpr
  intro c hc
  let B := Finset.univ.sup (fun i => padicValInt 3 (c i))
  filter_upwards [hv, hg B] with n hn hgn
  exact dot_ne_zero_of_valuation_gaps (v n) c B hn (hF c hc)
    (fun i => Finset.le_sup (f := fun j => padicValInt 3 (c j)) (Finset.mem_univ i)) hgn

/-- The rational version accepts the finite exceptional hyperplanes produced by
the subspace theorem directly. -/
theorem eventually_avoids_rational_hyperplanes (v : ℕ → ι → ℤ)
    (hv : ∀ᶠ n in atTop, ∀ i, v n i ≠ 0)
    (hg : ∀ B : ℕ, ∀ᶠ n in atTop, ∀ i j, i < j →
      padicValInt 3 (v n i) + B < padicValInt 3 (v n j))
    (F : Finset (ι → ℚ)) (hF : ∀ c ∈ F, ∃ i, c i ≠ 0) :
    ∀ᶠ n in atTop, ∀ c ∈ F, ∑ i, c i * (v n i : ℚ) ≠ 0 := by
  classical
  apply F.eventually_all.mpr
  intro c hc
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
  have hclear (i : ι) : ∃ d : ℤ, (d : ℚ) = ((b : ℤ) : ℚ) * c i := by
    obtain ⟨d,hd⟩ := hb i
    exact ⟨d,by simpa [zsmul_eq_mul] using hd⟩
  choose d hd using hclear
  obtain ⟨i,hi⟩ := hF c hc
  have hbq : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  have hdi : d i ≠ 0 := by
    intro h
    have hh := hd i
    rw [h, Int.cast_zero] at hh
    exact mul_ne_zero hbq hi hh.symm
  let B := Finset.univ.sup (fun j => padicValInt 3 (d j))
  filter_upwards [hv, hg B] with n hn hgn
  have hdot := dot_ne_zero_of_valuation_gaps (v n) d B hn ⟨i,hdi⟩
    (fun j => Finset.le_sup (f := fun k => padicValInt 3 (d k)) (Finset.mem_univ j)) hgn
  intro h
  apply hdot
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp_rw [hd, mul_assoc, ← Finset.mul_sum, h, mul_zero]


end CollatzConjecture.EqualSlopeBridgeIndependence

/-! A specialization of the rational p-adic Subspace Theorem to the three
places used by the equal-slope clock argument. The external result is an
explicit hypothesis. Its linear forms are coordinates at infinity and 3.
At 2 the first coordinate form is replaced by the sum of the coordinates. -/

namespace CollatzConjecture.BridgeSubspace

open Filter
open scoped BigOperators

/-- The integer sup norm in Schlickewei's version for integral points. -/
def height {k : ℕ} (x : Fin (k+1) → ℤ) : ℕ := Finset.univ.sup (fun i => (x i).natAbs)

/-- The exact product of values of the specified local linear forms. -/
noncomputable def localProduct {k : ℕ} (x : Fin (k+1) → ℤ) : ℚ :=
  (|(x 0 : ℚ)| * ∏ i : Fin k, |(x i.succ : ℚ)|) *
  (padicNorm 3 (x 0) * ∏ i : Fin k, padicNorm 3 (x i.succ)) *
  (padicNorm 2 ((x 0 + ∑ i : Fin k, x i.succ : ℤ) : ℚ) *
    ∏ i : Fin k, padicNorm 2 (x i.succ))

/-- Specialized published input, Bilu, Astérisque 317, Theorem 2.3.
For a nonempty cluster family the dimension is at least two, as in the
published theorem. The hyperplane coefficients are integral after clearing denominators. -/
def SubspaceInput (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : Finset (Fin (k+1) → ℤ),
    (∀ b ∈ B, b ≠ 0) ∧ ∀ x : Fin (k+1) → ℤ, x ≠ 0 →
    (localProduct x : ℝ) ≤ (height x : ℝ)^(-ε) →
    ∃ b ∈ B, ∑ i, b i * x i = 0

/-- The finite union of exceptional hyperplanes is incompatible with a
sequence that eventually avoids each individual nonzero integral relation. -/
theorem obstruction_of_avoidance {k : ℕ} (hST : SubspaceInput k)
    (x : ℕ → Fin (k+1) → ℤ) {ε : ℝ} (he : 0 < ε)
    (hn : ∀ᶠ n in atTop, x n ≠ 0)
    (hp : ∀ᶠ n in atTop, (localProduct (x n) : ℝ) ≤ (height (x n) : ℝ)^(-ε))
    (ha : ∀ b : Fin (k+1) → ℤ, b ≠ 0 →
      ∀ᶠ n in atTop, ∑ i, b i * x n i ≠ 0) : False := by
  obtain ⟨B,hB,hcover⟩ := hST ε he
  have hnz : ∀ᶠ n in atTop, ∀ b ∈ B, ∑ i, b i * x n i ≠ 0 :=
    B.eventually_all.mpr (fun b hb => ha b (hB b hb))
  obtain ⟨n,hxn,hpn,han⟩ := (hn.and (hp.and hnz)).exists
  obtain ⟨b,hb,hz⟩ := hcover (x n) hxn hpn
  exact han b hb hz

/-- The real-valued product estimate for the batch vector in its exact
affine recurrence. This is the analytic interface to the arithmetic product. -/
theorem batch_product_bound {k : ℕ} (x : Fin (k+1) → ℤ) (c : Fin k → ℤ)
    (t s : Fin k → ℕ) (J T : ℕ) (d₀ dT : ℤ)
    (h₀ : x 0 = 3^J*d₀)
    (hu : ∀ i : Fin k, x i.succ = 2^(t i)*3^(s i)*c i)
    (ht : x 0 + ∑ i : Fin k, x i.succ = 2^T*dT) :
    (localProduct x : ℝ) ≤ |(d₀ : ℝ)| / 2^T * ∏ i : Fin k, |(c i : ℝ)| := by
  have h := BridgeSProduct.local_forms_product Finset.univ
    (fun i : Fin k => x i.succ) c t s J T d₀ dT (x 0) h₀
    (fun i _ => hu i) ht
  change ((localProduct x : ℚ) : ℝ) ≤ _
  have h' : localProduct x ≤ |(d₀ : ℚ)| / 2^T * ∏ i : Fin k, |(c i : ℚ)| := h
  exact_mod_cast h'

/-- One compressed clock batch with `k` nonzero defect clusters. -/
structure Batch (k : ℕ) where
  J : ℕ
  T : ℕ
  input : ℤ
  output : ℤ
  time : Fin k → ℕ
  remainingOdds : Fin k → ℕ
  coeff : Fin k → ℤ
  closes : 3^J * input +
    ∑ i, 2^(time i) * 3^(remainingOdds i) * coeff i = 2^T * output

def Batch.point {k : ℕ} (b : Batch k) : Fin (k+1) → ℤ :=
  Fin.cases (3^b.J * b.input) (fun i => 2^(b.time i) * 3^(b.remainingOdds i) * b.coeff i)

noncomputable def Batch.budget {k : ℕ} (b : Batch k) : ℝ :=
  |(b.input : ℝ)| / 2^b.T * ∏ i : Fin k, |(b.coeff i : ℝ)|

theorem Batch.product_le {k : ℕ} (b : Batch k) : (localProduct b.point : ℝ) ≤ b.budget := by
  apply batch_product_bound b.point b.coeff b.time b.remainingOdds b.J b.T b.input b.output
  · rfl
  · intro i
    rfl
  · simpa [point] using b.closes

/-- Quantitative exponential height and product bounds imply the
negative-power threshold in the published theorem. -/
private theorem product_le_height_pow {H α β u y : ℝ}
    (ha : 0 < α) (hb : 0 < β) (hu : 0 < u) (hus : u ≤ Real.exp (β*H))
    (hyp : y ≤ Real.exp (-(α*H))) : y ≤ u^(-(α/β)) := by
  have hs := Real.rpow_le_rpow_of_nonpos hu hus (neg_nonpos.mpr (div_nonneg ha.le hb.le))
  apply hyp.trans (le_trans ?_ hs)
  rw [←Real.exp_mul]
  apply le_of_eq
  congr 1
  field_simp

/-- No sequence of exact batches can have exponential slack in the product
bound while successive ternary valuations separate. Chronological order
decreases the valuations, starting with the distinguished input coordinate.
The only number-theoretic assumption is the displayed specialization of
the published p-adic Subspace Theorem. -/
theorem no_separated_long_batches {k : ℕ} (hST : SubspaceInput k)
    (b : ℕ → Batch k) (H : ℕ → ℝ) {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hn : ∀ᶠ n in atTop, ∀ i, (b n).point i ≠ 0)
    (hh : ∀ᶠ n in atTop, (height (b n).point : ℝ) ≤ Real.exp (β*H n))
    (hs : ∀ᶠ n in atTop, (b n).budget ≤ Real.exp (-(α*H n)))
    (hg : ∀ B : ℕ, ∀ᶠ n in atTop, ∀ i j : Fin (k+1), i < j →
      padicValInt 3 ((b n).point j) + B < padicValInt 3 ((b n).point i)) : False := by
  classical
  let x : ℕ → Fin (k+1) → ℤ := fun n => (b n).point
  apply obstruction_of_avoidance hST x (div_pos ha hb)
  · filter_upwards [hn] with n hn
    intro hz
    exact hn 0 (by simpa using congrFun hz 0)
  · filter_upwards [hn,hh,hs] with n hn hh hs
    have hp : 0 < height (x n) := (Int.natAbs_pos.mpr (hn 0)).trans_le
      (Finset.le_sup (f:=fun i => ((x n) i).natAbs) (Finset.mem_univ 0))
    exact product_le_height_pow ha hb (by exact_mod_cast hp) hh ((b n).product_le.trans hs)
  · intro c hc
    obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! h
      exact hc (funext h)
    let v : ℕ → (Fin (k+1))ᵒᵈ → ℤ := x
    let w : (Fin (k+1))ᵒᵈ → ℤ := c
    have hsep : ∀ B : ℕ, ∀ᶠ n in atTop, ∀ i j : (Fin (k+1))ᵒᵈ, i < j →
        padicValInt 3 (v n i) + B < padicValInt 3 (v n j) := by
      intro B
      filter_upwards [hg B] with n hgn i j hij
      exact hgn j i hij
    have h := EqualSlopeBridgeIndependence.eventually_avoids_hyperplanes v hn hsep {w}
      (by intro c' hc'; simp only [Finset.mem_singleton] at hc'; subst c'; exact ⟨i,hi⟩)
    filter_upwards [h] with n h
    exact h w (Finset.mem_singleton_self _)

/-- With no nonzero compressed defects, the full dyadic modulus divides
the initial difference. This argument requires no external theorem. -/
theorem Batch.no_defect_duration_bound (b : Batch 0) (h : b.input ≠ 0) :
    2^b.T ≤ b.input.natAbs := by
  have he : (3:ℤ)^b.J * b.input = 2^b.T*b.output := by simpa using b.closes
  have hc : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  have hd : (2:ℤ)^b.T ∣ b.input := hc.pow_left.pow_right.dvd_of_dvd_mul_left ⟨b.output,he⟩
  obtain ⟨q,hq⟩ := hd
  have hn : q ≠ 0 := by intro hh; subst q; simp at hq; exact h hq
  rw [hq,Int.natAbs_mul,Int.natAbs_pow]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn)

/-- The published Subspace Theorem is used only in dimensions at least two.
The zero-defect case is included by the elementary divisibility argument. -/
theorem no_long_batches_all_dimensions
    (hST : ∀ k : ℕ, 0 < k → SubspaceInput k) {k : ℕ}
    (b : ℕ → Batch k) (H : ℕ → ℝ) {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hH : ∀ᶠ n in atTop, 0 < H n)
    (hn : ∀ᶠ n in atTop, ∀ i, (b n).point i ≠ 0)
    (hh : ∀ᶠ n in atTop, (height (b n).point : ℝ) ≤ Real.exp (β*H n))
    (hs : ∀ᶠ n in atTop, (b n).budget ≤ Real.exp (-(α*H n)))
    (hg : ∀ B : ℕ, ∀ᶠ n in atTop, ∀ i j : Fin (k+1), i < j →
      padicValInt 3 ((b n).point j) + B < padicValInt 3 ((b n).point i)) : False := by
  cases k with
  | zero =>
    obtain ⟨n,hp,hn,hs⟩ := (hH.and (hn.and hs)).exists
    have hi : (b n).input ≠ 0 := by
      intro hz
      apply hn 0
      simp [Batch.point, hz]
    have hB := (b n).no_defect_duration_bound hi
    have hBr : (2:ℝ)^(b n).T ≤ |((b n).input : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hB
    have h1 : 1 ≤ (b n).budget := by
      simpa [Batch.budget] using (one_le_div (by positivity : (0:ℝ)<2^(b n).T)).2 hBr
    have hlt := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha hp))
    exact (not_lt_of_ge (h1.trans hs)) hlt
  | succ k => exact no_separated_long_batches (hST (k+1) (by omega)) b H ha hb hn hh hs hg

end CollatzConjecture.BridgeSubspace

/-! Grouping boundedly many shared runs at a time.
The hypotheses can hold on different tails for different fixed batch sizes. -/

namespace CollatzConjecture.EqualSlopeBatch

open Filter

/-- Every interval of at most `q` runs retains a fraction `r` of its
initial log-height budget. Only actual boundary indices through `n` are used. -/
def Retains (q n : ℕ) (r : ℝ) (H : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n → j ≤ i + q → r * H i ≤ H j

/-- Telescope over disjoint batches, clipping the final batch to the last index. -/
theorem retention_power {q n : ℕ} {r : ℝ} {H : ℕ → ℝ} (hq : 0 < q)
    (hr : 0 ≤ r) (h : Retains q n r H) :
    r^(n/q+1) * H 0 ≤ H n := by
  have hk : ∀ k : ℕ, r^k * H 0 ≤ H (min (k*q) n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, pow_succ]
      have hs := h (min (k*q) n) (min (k*q+q) n) (by omega)
        (min_le_right _ _) (by omega)
      calc
        r^k*r*H 0 = r*(r^k*H 0) := by ring
        _ ≤ r*H (min (k*q) n) := mul_le_mul_of_nonneg_left ih hr
        _ ≤ H (min (k*q+q) n) := hs
  have hh : n ≤ (n/q+1)*q := by
    simpa only [Nat.mul_comm q (n/q+1)] using (Nat.lt_mul_div_succ n hq).le
  simpa only [min_eq_right hh] using hk (n/q+1)

/-- Finite logarithmic bound, including the loss of one possibly incomplete batch. -/
theorem count_budget {q n : ℕ} {r L A α : ℝ} {H : ℕ → ℝ}
    (hq : 0 < q) (hr : 0 < r) (hr1 : r ≤ 1)
    (hL : 0 < L) (hA : 0 < A) (hstart : L ≤ H 0)
    (hend : H n ≤ A * L^α) (h : Retains q n r H) :
    (q:ℝ)*((1-α)*Real.log L - Real.log A) ≤ ((n:ℝ)+q)*(-Real.log r) := by
  have hp := (mul_le_mul_of_nonneg_left hstart (by positivity : 0 ≤ r^(n/q+1))).trans
    ((retention_power hq hr.le h).trans hend)
  have hl := Real.log_le_log (by positivity : 0 < r^(n/q+1)*L) hp
  rw [Real.log_mul (by positivity) hL.ne', Real.log_pow, Real.log_mul hA.ne'
    (Real.rpow_pos_of_pos hL α).ne', Real.log_rpow hL] at hl
  push_cast at hl
  have hstep : (1-α)*Real.log L - Real.log A ≤
      (((n/q : ℕ):ℝ)+1)*(-Real.log r) := by linarith
  have hqr : ((n/q : ℕ):ℝ)*q ≤ (n:ℝ) := by exact_mod_cast Nat.div_mul_le_self n q
  have hneg : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.le hr1)
  calc
    _ ≤ (q:ℝ)*((((n/q : ℕ):ℝ)+1)*(-Real.log r)) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (((n/q : ℕ):ℝ)*q+q)*(-Real.log r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hneg

/-- A per-batch duration bound in shortcut time gives the retention inequality
for its affine residual-height clock. -/
theorem retains_of_short_batches {q n : ℕ} {d c L : ℝ} (t : ℕ → ℝ)
    (hd : 0 ≤ d) (hb : ∀ i j : ℕ, i ≤ j → j ≤ n → j ≤ i+q →
      t j-t i ≤ c*(L-d*t i)) : Retains q n (1-d*c) (fun i => L-d*t i) := by
  intro i j hij hjn hjq
  have hm := mul_le_mul_of_nonneg_left (hb i j hij hjn hjq) hd
  dsimp
  linarith only [hm]

/-- If every fixed batch size has the same retention fraction eventually, crossing
from budget L to at most A L^α with α<1 requires more than C log L runs for every C.
No uniform starting index in q is required. -/
theorem superlog_run_count {r α A : ℝ} {L : ℕ → ℝ} {n : ℕ → ℕ}
    {H : ℕ → ℕ → ℝ} (hr : 0 < r) (hr1 : r < 1) (ha : α < 1) (hA : 0 < A)
    (hgrow : Tendsto (fun k => Real.log (L k)) atTop atTop)
    (hL : ∀ᶠ k in atTop, 0 < L k)
    (hs : ∀ᶠ k in atTop, L k ≤ H k 0)
    (he : ∀ᶠ k in atTop, H k (n k) ≤ A * (L k)^α)
    (hb : ∀ q : ℕ, 0 < q → ∀ᶠ k in atTop, Retains q (n k) r (H k)) :
    ∀ C : ℝ, ∀ᶠ k in atTop, C * Real.log (L k) < (n k : ℝ) := by
  intro C
  let b := -Real.log r
  have hbpos : 0 < b := by
    dsimp [b]
    exact neg_pos.mpr (Real.log_neg hr hr1)
  obtain ⟨q0,hq0⟩ := exists_nat_gt ((C*b+1)/(1-α))
  let q := q0+1
  have hq : 0 < q := by dsimp [q]; omega
  have hcoeff : C*b+1 < (q:ℝ)*(1-α) := by
    apply (div_lt_iff₀ (by linarith : 0 < 1-α)).mp
    exact hq0.trans_le (by dsimp [q]; push_cast; linarith)
  have hg : ∀ᶠ k in atTop,
      max 1 ((q:ℝ)*(Real.log A+b)+1) ≤ Real.log (L k) :=
    (tendsto_atTop.1 hgrow) _
  filter_upwards [hL, hs, he, hb q hq, hg] with k hkL hks hke hkb hkg
  have hh := count_budget hq hr hr1.le hkL hA hks hke hkb
  change (q:ℝ)*((1-α)*Real.log (L k)-Real.log A) ≤ ((n k:ℝ)+q)*b at hh
  have hpos : 0 < Real.log (L k) := by linarith [le_max_left 1 ((q:ℝ)*(Real.log A+b)+1)]
  have hhigh : (q:ℝ)*(Real.log A+b)+1 ≤ Real.log (L k) :=
    (le_max_right _ _).trans hkg
  by_contra! hsml
  have ht := mul_le_mul_of_nonneg_right hsml hbpos.le
  have hc := mul_lt_mul_of_pos_right hcoeff hpos
  linarith only [hh,ht,hc,hhigh]

end CollatzConjecture.EqualSlopeBatch

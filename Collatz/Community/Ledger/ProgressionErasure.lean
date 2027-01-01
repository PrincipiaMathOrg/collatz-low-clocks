import Collatz.Community.Ledger.TritWeightStability

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Erasing a progression on one arm, with integer outputs and odd counts

For any power A, take the number p of incoming trits at most t/B for
a suitable B=B(A). Compare t shortcut steps from 3^p b+r and 3^p b+s
for b uniform in [2^t a,2^t(a+U)), U>0, 0<=r,s<=K*3^p. Every real
test bounded by one on the pair (odd count, final integer) differs
in expectation by at most C/t^A + 4*(K+2)/U.

* gap_law gives the reversed-gap bijection. The end state modulo
  3^(j+p) on odd count j sees the entering offset as just a translate
  by 3^j times 2^(-t) times r. The permutation argument adapts the
  affine permutation in ShortcutOddCountMoment.
* gap_residue_power uses TritWeightStability.glaze_finite for 4*j>=t
  and a dyadic moment for 4*j<t. No size constraint on r,s is needed
  for this residue comparison.
* track_power pays for endpoints by a telescoping shift of each
  progression. track_erase compares with the whole interval obtained
  by ranging s over all trits, for K>=1. Both use unnormalised sums,
  with the whole interval scaled down by 3^p in track_erase.

Motivated by Eric Hou n-a8a4989b01 and Anton Shakov n-4f04f92c49.
This is a one-arm comparison. Arbitrary joint tests of two evolved
arms and the arithmetic rank bound are outside the conclusion.
-/

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

/-- The gap since the last odd step is the first entry. Initial
even steps are implicit in the difference between t and the sum. -/
def extendEven : List ℕ+ → List ℕ+
  | [] => []
  | a::w => (a+1)::w

def extendGap (c : ℕ) (w : List ℕ+) : List ℕ+ :=
  if c=0 then extendEven w else 1::w

def gapCode : ℕ → ℕ → List ℕ+
  | 0, _ => []
  | t+1,x => extendGap (shortcutStep^[t] x % 2) (gapCode t x)

lemma extend_even_ne (w u : List ℕ+) : extendEven w ≠ 1::u := by
  cases w with
  | nil => simp [extendEven]
  | cons a w =>
    intro he
    have hh := congrArg (fun z : ℕ+ => (z:ℕ)) (List.cons.inj he).1
    change (a:ℕ)+1=1 at hh
    have := a.pos
    omega

lemma extend_even_injective : Function.Injective extendEven := by
  intro w u he
  cases w <;> cases u <;> simp [extendEven] at he ⊢
  exact he

lemma extend_unique {c d : ℕ} (hc : c < 2) (hd : d < 2)
    (h : extendGap c w=extendGap d u) : w=u ∧ c=d := by
  unfold extendGap at h
  split at h <;> split at h
  · exact ⟨extend_even_injective h,by omega⟩
  · exact (extend_even_ne _ _ h).elim
  · exact (extend_even_ne _ _ h.symm).elim
  · exact ⟨(List.cons.inj h).2,by omega⟩

lemma gap_length (t x : ℕ) : (gapCode t x).length = shortcutOddCount t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [gapCode,shortcutOddCount_succ_last,← ih]
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[t] x) with he|he
    · rw [he]; cases gapCode t x <;> rfl
    · rw [he]; rfl

lemma gap_weight (t x : ℕ) : taoTupleWeight (gapCode t x) ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [gapCode,extendGap]
    split
    · cases h : gapCode t x with
      | nil => simp [extendEven]
      | cons a w =>
        rw [h,taoTupleWeight_cons] at ih
        rw [extendEven,taoTupleWeight_cons]
        change (a:ℕ)+1+_ ≤ _
        omega
    · rw [taoTupleWeight_cons]
      change 1 + _ ≤ _
      omega

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

theorem gap_shift (t x i : ℕ) : gapCode t (x+2^t*i) = gapCode t x := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [gapCode,gapCode,pow_succ,mul_assoc,ih,shortcutIterate_add_two_pow_mul]
    rw [show 3^shortcutOddCount t x * (2*i) = 2*(3^shortcutOddCount t x * i) by ring]
    simp

lemma gap_phase (t x i : ℕ) :
    shortcutStep^[t] (x+2^t*i) % 2 = (shortcutStep^[t] x+i)%2 := by
  rw [shortcutIterate_add_two_pow_mul]
  have ho : 3^shortcutOddCount t x % 2 = 1 :=
    Nat.odd_iff.mp (show Odd (3:ℕ) by decide).pow
  rw [Nat.add_mod,Nat.mul_mod,ho,one_mul,Nat.mod_mod,← Nat.add_mod]

theorem gap_injective (hx : x < 2^t) (hy : y < 2^t)
    (h : gapCode t x=gapCode t y) : x=y := by
  induction t generalizing x y with
  | zero => norm_num at hx hy; omega
  | succ t ih =>
    rw [gapCode,gapCode] at h
    obtain ⟨hw,he⟩ := extend_unique (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h
    have hg (x) : gapCode t x = gapCode t (x%2^t) := by
      have hh := gap_shift t (x%2^t) (x/2^t)
      rw [Nat.mod_add_div] at hh
      exact hh
    rw [hg x, hg y] at hw
    have hp := Nat.two_pow_pos t
    have hv := ih (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hw
    have ha (x) : shortcutStep^[t] x % 2 =
        (shortcutStep^[t] (x%2^t)+x/2^t)%2 := by
      have hh := gap_phase t (x%2^t) (x/2^t)
      rw [Nat.mod_add_div] at hh
      exact hh
    rw [ha x,ha y,hv] at he
    rw [pow_succ] at hx hy
    have hu : x/2^t < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have hv' : y/2^t < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have hh : (x/2^t)%2=(y/2^t)%2 := Nat.ModEq.add_left_cancel' (shortcutStep^[t] (y%2^t)) he
    rw [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv'] at hh
    exact (Nat.mod_add_div x (2^t)).symm.trans (by rw [hh,hv,Nat.mod_add_div])

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

noncomputable def gapOffset (n : ℕ) (w : List ℕ+) : ZMod (3^n) :=
  taoSection7OffsetPrefix n w.length w

lemma gap_cons (n : ℕ) (a : ℕ+) (w : List ℕ+) :
    gapOffset n (a::w) = hf n ^ (a:ℕ) * (1+3*gapOffset n w) := by
  rw [gapOffset,List.length_cons,taoSection7OffsetPrefix_cons]
  have hh : ((2 : ZMod (3 ^ n)) ^ (a:ℕ))⁻¹ = hf n ^ (a:ℕ) := by
    refine left_inv_eq_right_inv (taoZModThreePow_inv_two_pow_mul n _) ?_
    rw [← mul_pow,two_mul_hf,one_pow]
  rw [hh]
  rfl

lemma gap_offset_even (n : ℕ) (w : List ℕ+) :
    gapOffset n (extendEven w) = hf n * gapOffset n w := by
  cases w with
  | nil => simp [extendEven,gapOffset,taoSection7OffsetPrefix]
  | cons a w =>
    rw [extendEven,gap_cons,gap_cons,show ((a+1:ℕ+):ℕ)=(a:ℕ)+1 by rfl,pow_succ',mul_assoc]

theorem gap_intercept (n t x : ℕ) :
    gapOffset n (gapCode t x) = hf n ^ t * (interceptAt t x : ℕ) := by
  induction t with
  | zero =>
    simp [gapCode,gapOffset,taoSection7OffsetPrefix,interceptAt,shortcutOddCount]
  | succ t ih =>
    rw [gapCode,extendGap]
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[t] x) with he|he
    · rw [ite_eq_left he,gap_offset_even,ih,(child_even he).1,pow_succ',mul_assoc]
    · rw [ite_eq_right (by omega),gap_cons,ih,(child_odd he).1]
      push_cast
      have hh : hf n ^ t * (2:ZMod (3^n))^t = 1 := by
        rw [← mul_pow,mul_comm (hf n),two_mul_hf,one_pow]
      rw [pow_succ' (hf n) t,mul_assoc (hf n),mul_add (hf n ^ t), hh]
      change hf n ^ 1 * _ = _
      ring

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

lemma gap_extend (hx : x < 2^t) (c : ℕ) (hc : c < 2) :
    ∃ z < 2^(t+1), gapCode (t+1) z = extendGap c (gapCode t x) := by
  by_cases he : shortcutStep^[t] x % 2 = c
  · exact ⟨x,by rw [pow_succ]; omega,by rw [gapCode,he]⟩
  have hh := child_parity t x
  have hu : shortcutStep^[t] (x+2^t) % 2 = c := by omega
  have hv := gap_shift t x 1
  rw [mul_one] at hv
  exact ⟨x+2^t,by rw [pow_succ]; omega,by rw [gapCode,hu,hv]⟩

theorem gap_onto (ht : taoTupleWeight w ≤ t) :
    ∃ x < 2^t, gapCode t x=w := by
  induction t generalizing w with
  | zero =>
    cases w with
    | nil => exact ⟨0,by norm_num,rfl⟩
    | cons a w =>
      rw [taoTupleWeight_cons] at ht
      have := a.pos
      omega
  | succ t ih =>
    cases w with
    | nil =>
      obtain ⟨x,hx,he⟩ := ih (w:=[]) (by simp)
      obtain ⟨z,hz,h⟩ := gap_extend hx 0 (by decide)
      exact ⟨z,hz,by rw [h,he]; rfl⟩
    | cons a w =>
      rw [taoTupleWeight_cons] at ht
      by_cases hg : a=1
      · subst a
        change 1 + _ ≤ _ at ht
        obtain ⟨x,hx,he⟩ := ih (w:=w) (by omega)
        obtain ⟨z,hz,h⟩ := gap_extend hx 1 (by decide)
        exact ⟨z,hz,by rw [h,he]; rfl⟩
      have hp : 1 < (a:ℕ) := by
        have h1 := a.pos
        have hn : (a:ℕ) ≠ 1 := fun h => hg (Subtype.ext h)
        omega
      let b : ℕ+ := ⟨(a:ℕ)-1,by omega⟩
      have hba : b+1=a := Subtype.ext (show (a:ℕ)-1+1=(a:ℕ) by omega)
      have hb : (b:ℕ)=(a:ℕ)-1 := rfl
      obtain ⟨x,hx,he⟩ := ih (w:=b::w) (by rw [taoTupleWeight_cons,hb]; omega)
      obtain ⟨z,hz,h⟩ := gap_extend hx 0 (by decide)
      exact ⟨z,hz,by rw [h,he]; simp [extendGap,extendEven,hba]⟩

theorem gap_word_sum (t j : ℕ) (f : List ℕ+ → ℝ) :
    (∑ x ∈ (range (2^t)).filter (fun x => shortcutOddCount t x=j), f (gapCode t x)) =
      ∑ w ∈ shortWords t j, f w := by
  refine sum_bij (fun x _ => gapCode t x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_shortWords.mpr ⟨(gap_length _ _).trans (mem_filter.mp hx).2,gap_weight _ _⟩
  · intro x hx y hy he
    exact gap_injective (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1) he
  · intro w hw
    obtain ⟨hw1,hw2⟩ := mem_shortWords.mp hw
    obtain ⟨x,hx,he⟩ := gap_onto hw2
    exact ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,by rw [← gap_length,he,hw1]⟩,he⟩

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

lemma gap_mod (t x : ℕ) : gapCode t (x%2^t)=gapCode t x := by
  have hh := gap_shift t (x%2^t) (x/2^t)
  rw [Nat.mod_add_div] at hh
  exact hh.symm

theorem gap_identity (n t x : ℕ) :
    (shortcutStep^[t] x : ZMod (3^n)) =
      gapOffset n (gapCode t x) + 3^shortcutOddCount t x*(hf n^t*x) := by
  rw [gap_intercept]
  have h := congrArg (fun z : ℕ => (z:ZMod (3^n))) (intercept_sum t x)
  push_cast at h
  have hh : hf n ^ t * (2:ZMod (3^n))^t = 1 := by
    rw [← mul_pow,mul_comm (hf n),two_mul_hf,one_pow]
  calc
    _ = (hf n ^ t * (2:ZMod (3^n))^t) * (shortcutStep^[t] x : ZMod (3^n)) := by rw [hh,one_mul]
    _ = _ := by rw [mul_assoc,← h]; ring

/-- Only the entering residue and the low binary word survive modulo 3^(j+h). -/
theorem gap_residue (t h x r : ℕ) (hj : shortcutOddCount t (3^h*x+r)=j) :
    (shortcutStep^[t] (3^h*x+r) : ZMod (3^(j+h))) =
      gapOffset (j+h) (gapCode t ((3^h*x+r)%2^t)) +
        3^j*(hf (j+h)^t*r) := by
  rw [gap_mod,gap_identity,hj]
  push_cast
  have he : (3:ZMod (3^(j+h)))^j*3^h = 0 := by
    rw [← pow_add]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (3^(j+h))
  rw [mul_add,mul_add (3^j),show (3:ZMod (3^(j+h)))^j*(hf (j+h)^t*(3^h*x))=0 by
    rw [show (3:ZMod (3^(j+h)))^j*(hf (j+h)^t*(3^h*x))=
      ((3:ZMod (3^(j+h)))^j*3^h)*(hf (j+h)^t*x) by ring,he,zero_mul],zero_add]

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

/-- The same affine permutation as in ShortcutOddCountMoment, with any incoming trits. -/
theorem gap_perm (t h r : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (2 ^ t), f ((3^h * i + r) % 2 ^ t)) = ∑ i ∈ range (2 ^ t), f i := by
  let e (i : Fin (2 ^ t)) : Fin (2 ^ t) :=
    ⟨(3^h * (i : ℕ) + r) % 2 ^ t, Nat.mod_lt _ (by positivity)⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hmod : Nat.ModEq (2 ^ t) (3^h * (x : ℕ) + r) (3^h * (y : ℕ) + r) :=
      congrArg Fin.val hxy
    have hcop : Nat.Coprime (2 ^ t) (3^h) := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    have heq := (Nat.ModEq.add_right_cancel' r hmod).cancel_left_of_coprime hcop
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
      using heq)
  let E := Equiv.ofBijective e ((Finite.injective_iff_bijective).1 hi)
  let g (i : ℕ) := f ((3^h * i + r) % 2 ^ t)
  have hsum : (∑ i : Fin (2 ^ t), g (i : ℕ)) =
      ∑ i : Fin (2 ^ t), f (i : ℕ) :=
    Equiv.sum_comp E (fun i : Fin (2 ^ t) => f i)
  simpa only [Fin.sum_univ_eq_sum_range] using hsum

theorem gap_filter (t h r j : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ (range (2^t)).filter (fun i => shortcutOddCount t (3^h*i+r)=j),
        f ((3^h*i+r)%2^t)) =
      ∑ i ∈ (range (2^t)).filter (fun i => shortcutOddCount t i=j), f i := by
  rw [sum_filter,sum_filter]
  simpa only [shortcutOddCount_mod_pow] using
    gap_perm t h r (fun i => if shortcutOddCount t i=j then f i else 0)

noncomputable def gapSlice (t h r j : ℕ) (f : ZMod (3^(j+h)) → ℝ) : ℝ :=
  ∑ i ∈ (range (2^t)).filter (fun i => shortcutOddCount t (3^h*i+r)=j),
    f (shortcutStep^[t] (3^h*i+r))

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

/-- Uniform low bits and a fixed odd count give the exact finite gap sum. -/
theorem gap_law (t h r j : ℕ) (f : ZMod (3^(j+h)) → ℝ) :
    gapSlice t h r j f = ∑ w ∈ shortWords t j,
      f (taoSection7OffsetPrefix (j+h) j w + 3^j*(hf (j+h)^t*r)) := by
  let g (w : List ℕ+) := f (gapOffset (j+h) w + 3^j*(hf (j+h)^t*r))
  calc
    _ = ∑ i ∈ (range (2^t)).filter (fun i => shortcutOddCount t (3^h*i+r)=j),
        g (gapCode t ((3^h*i+r)%2^t)) := by
          refine sum_congr rfl fun i hi => ?_
          rw [gap_residue t h i r (mem_filter.mp hi).2]
    _ = ∑ i ∈ (range (2^t)).filter (fun i => shortcutOddCount t i=j),
        g (gapCode t i) := gap_filter t h r j (fun i => g (gapCode t i))
    _ = ∑ w ∈ shortWords t j, g w := gap_word_sum t j g
    _ = _ := by
      refine sum_congr rfl fun w hw => ?_
      dsimp [g,gapOffset]
      rw [(mem_shortWords.mp hw).1]

theorem gap_many (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ t h r s j : ℕ, 0 < t → B*h ≤ t → t ≤ 4*j →
      ∀ f : ZMod (3^(j+h)) → ℝ, (∀ z, |f z| ≤ 1) →
        |gapSlice t h r j f - gapSlice t h s j f| ≤ C/(t:ℝ)^A * 2^t := by
  obtain ⟨B,C,hB,hC,h⟩ := glaze_finite A
  refine ⟨4*B,C*4^A,by positivity,by positivity,?_⟩
  intro t p r s j ht hp hj f hf'
  rw [gap_law,gap_law]
  rw [mul_assoc] at hp
  have hm : B*((j+p)-j) ≤ j+p := by rw [Nat.add_sub_cancel_left]; omega
  refine (h (j+p) j t (by omega) (by omega) hm (hf (j+p)^t*r) (hf (j+p)^t*s) (fun _ z => f z)
    (fun _ z => hf' z)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hl : (t:ℝ) ≤ (4:ℝ)*(↑(j+p):ℝ) := by exact_mod_cast (show t ≤ 4*(j+p) by omega)
  have hn : 0 < (↑(j+p):ℝ) := by exact_mod_cast (show 0 < j+p by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) hC.le

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

lemma gap_few_power (hj : 4*j ≤ t) :
    1 ≤ (6/5:ℝ)^t * (1/2:ℝ)^j := by
  calc
    _ = (2:ℝ)^j * (1/2:ℝ)^j := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine le_trans (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ (6/5)^4 by norm_num) j) ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hj

lemma gap_few_decay (A : ℕ) (ht : 0 < t) :
    (9/10:ℝ)^t ≤ (A.factorial : ℝ) * 12800^A / (t:ℝ)^A := by
  refine le_trans ?_ (lift_exponential A t ht)
  have he : (9/10:ℝ) ≤ Real.exp (-(1/12800:ℝ)) :=
    le_trans (by norm_num) (Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ (by norm_num) he t).trans ?_
  rw [← Real.exp_nat_mul,show (t:ℝ) * -(1/12800)= -t / 12800 by ring]

lemma gap_few_count (hj : 4*j ≤ t) (h r : ℕ) :
    (∑ _i ∈ (range (2^t)).filter (fun i => shortcutOddCount t (3^h*i+r)=j), (1:ℝ)) ≤
      (9/10:ℝ)^t * 2^t := by
  rw [gap_filter t h r j (fun _ => 1)]
  have he := sum_shortcutOddCount_pow_dyadic (1/2:ℝ) t 1
  rw [mul_one,one_smul] at he
  calc
    _ ≤ ∑ i ∈ (range (2^t)).filter (fun i => shortcutOddCount t i=j),
          (6/5:ℝ)^t * (1/2:ℝ)^shortcutOddCount t i := by
      refine sum_le_sum fun i hi => ?_
      rw [(mem_filter.mp hi).2]
      exact gap_few_power hj
    _ ≤ ∑ i ∈ range (2^t), (6/5:ℝ)^t * (1/2:ℝ)^shortcutOddCount t i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [← mul_sum,he,← mul_pow,← mul_pow]; norm_num

theorem gap_few (A h r : ℕ) (ht : 0 < t) (hj : 4*j ≤ t)
    (f : ZMod (3^(j+h)) → ℝ) (hf' : ∀ z, |f z| ≤ 1) :
    |gapSlice t h r j f| ≤ ((A.factorial : ℝ) * 12800^A / (t:ℝ)^A) * 2^t := by
  unfold gapSlice
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun _ _ => hf' _)).trans
    ((gap_few_count hj h r).trans (mul_le_mul_of_nonneg_right (gap_few_decay A ht) (by positivity))))

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

lemma gap_slice_power (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ t h r s j : ℕ, 0 < t → B*h ≤ t →
      ∀ f : ZMod (3^(j+h)) → ℝ, (∀ z, |f z| ≤ 1) →
        |gapSlice t h r j f - gapSlice t h s j f| ≤ C/(t:ℝ)^A * 2^t := by
  obtain ⟨B,C,hB,hC,h⟩ := gap_many A
  let D := (A.factorial : ℝ)*12800^A
  have hd : 0 < D := by unfold D; positivity
  refine ⟨B,max C (D+D),hB,lt_max_of_lt_left hC,?_⟩
  intro t p r s j ht hp f hf'
  rcases le_total t (4*j) with hj|hj
  · exact (h t p r s j ht hp hj f hf').trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)) (by positivity))
  · refine (abs_sub _ _).trans ((add_le_add (gap_few A p r ht hj f hf')
      (gap_few A p s ht hj f hf')).trans ?_)
    rw [← add_mul,← add_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_max_right C (D+D)) (by positivity)) (by positivity)

noncomputable def gapTest (t h r : ℕ) (f : (j : ℕ) → ZMod (3^(j+h)) → ℝ) : ℝ :=
  ∑ x ∈ range (2^t), f (shortcutOddCount t (3^h*x+r)) (shortcutStep^[t] (3^h*x+r))

lemma gap_decompose (t h r : ℕ) (f : (j : ℕ) → ZMod (3^(j+h)) → ℝ) :
    gapTest t h r f = ∑ j ∈ range (t+1), gapSlice t h r j (f j) := by
  have hmap : ∀ i ∈ range (2^t), shortcutOddCount t (3^h*i+r) ∈ range (t+1) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le t _))
  unfold gapTest
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
  exact congrArg (fun q => f q (shortcutStep^[t] (3^h*i+r))) (mem_filter.mp hi).2

/-- Uniform in the entering offsets. Retain the odd count and *all* j+h exit trits. -/
theorem gap_residue_power (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ t h r s : ℕ, 0 < t → B*h ≤ t →
      ∀ f : (j : ℕ) → ZMod (3^(j+h)) → ℝ, (∀ j z, |f j z| ≤ 1) →
        |gapTest t h r f - gapTest t h s f| ≤ C/(t:ℝ)^A * 2^t := by
  obtain ⟨B,C,hB,hC,h⟩ := gap_slice_power (A+1)
  refine ⟨B,2*C,hB,by positivity,?_⟩
  intro t p r s ht hp f hf'
  rw [gap_decompose,gap_decompose,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun j _ => h t p r s j ht hp (f j) (hf' j))).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  refine (mul_le_mul_of_nonneg_right (show (t:ℝ)+1 ≤ 2*t by linarith) (by positivity)).trans ?_
  have h0 : (0:ℝ) < t := by linarith
  rw [pow_succ (t:ℝ)]
  exact le_of_eq (by field_simp)

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

variable {U P E Q : ℕ} {F : ℕ → ℕ → ℝ}

lemma track_intercept (t x : ℕ) :
    interceptAt t x ≤ 2^t*3^shortcutOddCount t x := by
  induction t with
  | zero => simp [interceptAt,shortcutOddCount]
  | succ t ih =>
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[t] x) with he|he
    · obtain ⟨h1,h2⟩ := child_even he
      rw [h1,h2,pow_succ,mul_right_comm]
      omega
    · obtain ⟨h1,h2⟩ := child_odd he
      rw [h1,h2,pow_succ (2:ℕ),pow_succ (3:ℕ)]
      have hp : 2^t ≤ 2^t*3^shortcutOddCount t x :=
        Nat.le_mul_of_pos_right _ (by positivity)
      rw [show (2:ℕ)^t*2*(3^shortcutOddCount t x*3)=6*(2^t*3^shortcutOddCount t x) by ring]
      omega

/-- A low word gives an endpoint within a bounded number of strides. -/
theorem track_image (ht : x < 2^t) (hr : r ≤ K*3^p) :
    shortcutStep^[t] (3^p*x+r) < (K+2)*3^(shortcutOddCount t (3^p*x+r)+p) := by
  let z := 3^p*x+r
  let j := shortcutOddCount t z
  have ha : 2^t+z < (K+2)*3^p*2^t := by
    have hu : 2^t ≤ 3^p*2^t := Nat.le_mul_of_pos_left _ (by positivity)
    have hv : r ≤ K*3^p*2^t := hr.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hw := Nat.mul_lt_mul_of_pos_left ht (by positivity : 0 < 3^p)
    rw [add_mul,add_mul,mul_assoc 2]
    unfold z
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^t)
  rw [← intercept_sum]
  change interceptAt t z + 3^j*z < 2^t*((K+2)*3^(j+p))
  calc
    _ ≤ 2^t*3^j + 3^j*z := Nat.add_le_add_right (track_intercept t z) _
    _ = 3^j*(2^t+z) := by ring
    _ < 3^j*((K+2)*3^p*2^t) := Nat.mul_lt_mul_of_pos_left ha (by positivity)
    _ = _ := by rw [pow_add]; ring

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

variable {U P E Q : ℕ} {F : ℕ → ℕ → ℝ}

theorem track_range (a U P : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Ico (P*a) (P*(a+U)), f b =
      ∑ x ∈ range P, ∑ i ∈ range U, f (x+P*(a+i)) := by
  rw [sum_Ico_eq_sum_range,mul_add,Nat.add_sub_cancel_left]
  induction U with
  | zero => simp
  | succ U ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ _ U,sum_add_distrib]
    refine congrArg (_ + ·) (sum_congr rfl fun x _ => ?_)
    exact congrArg f (by ring)

lemma track_bounded (U : ℕ) (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    |∑ i ∈ range U, g i| ≤ U := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => hg i)).trans ?_)
  simp

lemma track_shift (U q : ℕ) (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    |(∑ i ∈ range U, g (q+i)) - (∑ i ∈ range U, g i)| ≤ 2*q := by
  have he : (∑ i ∈ range U, g (q+i)) - (∑ i ∈ range U, g i) =
      (∑ i ∈ range q, g (U+i)) - (∑ i ∈ range q, g i) := by
    have hh := sum_range_add g q U
    rw [Nat.add_comm q U,sum_range_add] at hh
    linarith
  rw [he,two_mul]
  exact (abs_sub _ _).trans (add_le_add (track_bounded q _ (fun i => hg (U+i)))
    (track_bounded q _ hg))

theorem track_round (a U : ℕ) (hQ : 0 < Q) (hE : E < (K+2)*Q)
    (g : ℕ → ℝ) (hg : ∀ y, |g y| ≤ 1) :
    |(∑ i ∈ range U, g (E+Q*(a+i))) - (∑ i ∈ range U, g (E%Q+Q*(a+i)))| ≤
      2*((K:ℝ)+2) := by
  let z (i : ℕ) := g (E%Q+Q*(a+i))
  have he (i : ℕ) : g (E+Q*(a+i)) = z (E/Q+i) := by
    refine congrArg g ?_
    rw [show E%Q+Q*(a+(E/Q+i))=E%Q+Q*(E/Q)+Q*(a+i) by ring,Nat.mod_add_div]
  have hq : E/Q < K+2 := (Nat.div_lt_iff_lt_mul hQ).mpr hE
  simp_rw [he]
  refine (track_shift U (E/Q) z (fun _ => hg _)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact_mod_cast hq.le

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

variable {U P E Q : ℕ} {F : ℕ → ℕ → ℝ}

noncomputable def trackTest (p a U : ℕ) (F : ℕ → ℕ → ℝ)
    (j : ℕ) (z : ZMod (3^(j+p))) : ℝ :=
  (∑ i ∈ range U, F j (z.val+3^(j+p)*(a+i))) / U

lemma track_test_bound (p a U : ℕ) (hf' : ∀ j y, |F j y| ≤ 1) :
    ∀ j z, |trackTest p a U F j z| ≤ 1 := by
  intro j z
  by_cases hu : U=0
  · simp [trackTest,hu]
  rw [trackTest,abs_div,show |(U:ℝ)|=U from abs_of_nonneg (Nat.cast_nonneg U),div_le_iff₀ (by positivity),one_mul]
  exact track_bounded _ _ (fun _ => hf' j _)

theorem track_row (a : ℕ) (hU : 0 < U) (hx : x < 2^t) (hr : r ≤ K*3^p)
    (hf' : ∀ j y, |F j y| ≤ 1) :
    |(∑ i ∈ range U, F (shortcutOddCount t (3^p*(x+2^t*(a+i))+r))
                       (shortcutStep^[t] (3^p*(x+2^t*(a+i))+r))) -
      (U:ℝ)*trackTest p a U F (shortcutOddCount t (3^p*x+r))
                            (shortcutStep^[t] (3^p*x+r))| ≤ 2*((K:ℝ)+2) := by
  have he (i : ℕ) : 3^p*(x+2^t*(a+i))+r = 3^p*x+r+2^t*(3^p*(a+i)) := by ring
  simp_rw [he,shortcutOddCount_add_pow,shortcutIterate_add_two_pow_mul]
  rw [trackTest,mul_div_cancel₀ _ (by positivity : (U:ℝ) ≠ 0),ZMod.val_natCast]
  simp_rw [← mul_assoc (3^shortcutOddCount t (3^p*x+r)) (3^p),← pow_add]
  exact track_round a U (by positivity) (track_image hx hr) _ (hf' _)

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

variable {U P E Q : ℕ} {F : ℕ → ℕ → ℝ}

/-- Test the actual odd count and integer output of a uniform progression. -/
noncomputable def trackSum (t p r a U : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ b ∈ Ico (2^t*a) (2^t*(a+U)), F (shortcutOddCount t (3^p*b+r)) (shortcutStep^[t] (3^p*b+r))

lemma track_comparison (a : ℕ) (hU : 0 < U) (t : ℕ) (hr : r ≤ K*3^p)
    (hf' : ∀ j y, |F j y| ≤ 1) :
    |trackSum t p r a U F - (U:ℝ)*gapTest t p r (trackTest p a U F)| ≤
      2*((K:ℝ)+2)*2^t := by
  rw [trackSum,track_range,gapTest,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun x hx => track_row a hU (mem_range.mp hx) hr hf')).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

lemma track_three {x y u v b c : ℝ} (hx : |x-u| ≤ b) (hy : |y-v| ≤ b)
    (h : |u-v| ≤ c) : |x-y| ≤ c + 2*b := by
  rw [abs_le] at *
  constructor <;> linarith

/-- Two incoming residues, bounded test of both output statistics.
The endpoint loss is independent of the tested power and of t. -/
theorem track_power (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ t p r s a U K : ℕ, 0 < t → B*p ≤ t → 0 < U → r ≤ K*3^p → s ≤ K*3^p →
      ∀ F : ℕ → ℕ → ℝ, (∀ j y, |F j y| ≤ 1) →
        |trackSum t p r a U F - trackSum t p s a U F| ≤
          (C/(t:ℝ)^A * U + 4*((K:ℝ)+2))*2^t := by
  obtain ⟨B,C,hB,hC,h⟩ := gap_residue_power A
  refine ⟨B,C,hB,hC,?_⟩
  intro t p r s a U K ht hp hU hr hs F hf'
  have hu := h t p r s ht hp _ (track_test_bound p a U hf')
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg U)
  rw [← show |(U:ℝ)|=U from abs_of_nonneg (Nat.cast_nonneg U),← abs_mul,mul_sub] at hv
  refine (track_three (track_comparison a hU t hr hf')
    (track_comparison a hU t hs hf') hv).trans ?_
  rw [show |(U:ℝ)|=U from abs_of_nonneg (Nat.cast_nonneg U)]
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.ProgressionErasure

namespace CollatzConjecture.Ceiling.ProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritWeightStability TritCollision JointGridLaw
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

variable {c d p : ℕ} {u : List ℕ+}

variable {U P E Q : ℕ} {F : ℕ → ℕ → ℝ}

/-- The uniform interval corresponding to all starting trits. -/
noncomputable def trackFull (t p a U : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ z ∈ Ico (3^p*(2^t*a)) (3^p*(2^t*(a+U))), F (shortcutOddCount t z) (shortcutStep^[t] z)

lemma track_full (t p a U : ℕ) (F : ℕ → ℕ → ℝ) :
    trackFull t p a U F = ∑ r ∈ range (3^p), trackSum t p r a U F := by
  rw [trackFull,mul_add (2^t) a U,track_range]
  refine sum_congr rfl fun r _ => ?_
  rw [trackSum,mul_add (2^t) a U,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  refine sum_congr rfl fun i _ => ?_
  congr 2 <;> ring

lemma track_average (P : ℕ) (hp : 0 < P) (f : ℕ → ℝ) (x y : ℝ)
    (h : ∀ i < P, |x-f i| ≤ y) :
    |x-(∑ i ∈ range P, f i)/P| ≤ y := by
  have he : x-(∑ i ∈ range P, f i)/P = (∑ i ∈ range P, (x-f i))/P := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ (by positivity : (P:ℝ) ≠ 0)]
  rw [he,abs_div,show |(P:ℝ)|=P from abs_of_nonneg (Nat.cast_nonneg P),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun i hi => h i (mem_range.mp hi))).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

/-- Erase an entering progression by comparison with the full interval.
Divide both sides by 2^t U to compare probability laws. -/
theorem track_erase (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ t p r a U K : ℕ, 0 < t → B*p ≤ t → 0 < U → 1 ≤ K → r ≤ K*3^p →
      ∀ F : ℕ → ℕ → ℝ, (∀ j y, |F j y| ≤ 1) →
        |trackSum t p r a U F - trackFull t p a U F / 3^p| ≤
          (C/(t:ℝ)^A * U + 4*((K:ℝ)+2))*2^t := by
  obtain ⟨B,C,hB,hC,h⟩ := track_power A
  refine ⟨B,C,hB,hC,?_⟩
  intro t p r a U K ht hp hU hK hr F hf'
  rw [track_full,← show (↑(3^p:ℕ):ℝ)=3^p by norm_cast]
  refine track_average (3^p) (by positivity) _ _ _ fun s hs => ?_
  exact h t p r s a U K ht hp hU hr (hs.le.trans (Nat.le_mul_of_pos_left _ hK)) F hf'

end CollatzConjecture.Ceiling.ProgressionErasure

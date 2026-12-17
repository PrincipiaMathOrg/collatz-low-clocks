import Collatz.Community.Ledger.FitsWindowDeterminant

/-!
# Recovering a suffix from a signed integer

A congruence for the common multiplier gives an integer C for every
record. Equality of C fixes the last k letters when the coefficient
of the offset is odd and the full odd counts agree. This needs no
bound on the size of C or assumption on the choice of the slope.
-/

namespace CollatzConjecture.FitsBinarySuffix
open FitsWindowDeterminant

private theorem last (p : List Bool) (b : Bool) :
    (2 : ℤ) ∣ offset (p ++ [b]) ↔ b = false := by
  cases b
  · simp [offset_append, offset]
  · simp only [offset_append, offset, List.length_singleton, pow_one, List.length_nil,
      pow_zero, mul_zero, add_zero, mul_one]
    rw [dvd_add_right (dvd_mul_right _ _)]
    have h : ¬ (2:ℤ) ∣ 3^(p.count true) :=
      fun he => (by decide : ¬ (2:ℤ) ∣ 3) (Int.prime_two.dvd_of_dvd_pow he)
    simp [h]

theorem common {k : ℕ} {p q : List Bool}
    (len : p.length = q.length) (le : k ≤ p.length)
    (cnt : p.count true = q.count true)
    (hd : (2 : ℤ)^k ∣ offset p - offset q) :
    ∃ u v s : List Bool, p = u ++ s ∧ q = v ++ s ∧ s.length = k := by
  induction k generalizing p q with
  | zero => exact ⟨p,q,[],by simp,by simp,rfl⟩
  | succ k ih =>
    cases p using List.reverseRecOn with
    | nil => simp at le
    | append_singleton p a =>
      cases q using List.reverseRecOn with
      | nil => simp at len
      | append_singleton q b =>
        simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff,
          Nat.add_le_add_iff_right] at len le
        rw [pow_succ'] at hd
        have even := (dvd_mul_right _ _).trans hd
        have iff : a = false ↔ b = false := by
          rw [← last p, ← last q]
          exact ⟨fun h => (dvd_sub_right h).mp even, fun h => (dvd_sub_left h).mp even⟩
        have eq : a = b := by cases a <;> cases b <;> simp_all
        subst b
        simp only [List.count_append,Nat.add_right_cancel_iff] at cnt
        rw [offset_append,offset_append,cnt,List.length_singleton,pow_one,
          add_sub_add_right_eq_sub,← mul_sub] at hd
        obtain ⟨u,v,s,hp,hq,hs⟩ := ih len le cnt
          ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp hd)
        exact ⟨u,v,s++[a],by simp [hp],by simp [hq],by simp [hs]⟩

def P (w : List Bool) (d : ℤ) : ℤ := 2^w.length * (1+d) + offset w

def Code (r k : ℕ) (A B C x d : ℤ) (w : List Bool) : Prop :=
  A * 2^k * x - B * P w d = C * 3^r

/-- The same slope can be applied to every retained record in the group. -/
theorem encode {H J a r k : ℕ} {A B x d : ℤ} {w : List Bool}
    (pos : J+k = a+w.length)
    (slope : (3:ℤ)^r ∣ 2^(H+J)*B-A)
    (legal : (3:ℤ)^r ∣ 2^(H+a+w.length)*x-P w d) :
    ∃ C : ℤ, Code r k A B C x d w := by
  have both := dvd_sub (dvd_mul_of_dvd_right legal B)
    (dvd_mul_of_dvd_left slope (2^k*x))
  rw [show H+a+w.length = H+J+k by omega,pow_add 2 (H+J) k] at both
  obtain ⟨C,h⟩ := both
  exact ⟨C,by unfold Code; linear_combination h⟩

theorem recover {r k : ℕ} {A B C x y d e : ℤ} {p q : List Bool}
    (odd : ¬ (2:ℤ) ∣ B) (len : p.length = q.length) (le : k ≤ p.length)
    (cnt : p.count true = q.count true)
    (hp : Code r k A B C x d p) (hq : Code r k A B C y e q) :
    p.drop (p.length-k) = q.drop (q.length-k) := by
  unfold Code P at hp hq
  rw [← len] at hq
  have hd : (2:ℤ)^k ∣ B * (offset p - offset q) := by
    use A*(x-y)-B*2^(p.length-k)*(d-e)
    have he : (2:ℤ)^p.length = 2^k * 2^(p.length-k) := by
      rw [← pow_add,Nat.add_sub_of_le le]
    rw [he] at hp hq
    linear_combination hq - hp
  obtain ⟨u,v,s,rfl,rfl,hs⟩ := common len le cnt
    (Int.prime_two.pow_dvd_of_dvd_mul_left _ odd hd)
  simp [List.length_append,hs]

#print axioms encode
#print axioms recover
end CollatzConjecture.FitsBinarySuffix

/-!
# A common odd multiplier from the endpoint determinant

Here x is the length of the initial change and e is the exclusive end
of the last change, measured in the same augmented string. The last
change has length L. All lift and offset differences are signed.
-/

namespace CollatzConjecture.FitsBinarySlope

/-- Comparing the powers of two in a vanishing determinant requires
only the odd part of the lift difference and an upper bound on the
power of two dividing the last offset difference. -/
theorem position {x e L b c : ℕ} {t z t' z' A B : ℤ}
    (xe : x ≤ e) (ht : t = 2^b * B) (hz : z = 2^c * A)
    (odd : ¬ (2 : ℤ) ∣ B)
    (det : 2^(e-x) * z * t' = z' * t)
    (last : ¬ (2 : ℤ)^L ∣ z') :
    e+c < x+b+L := by
  by_contra! bad
  have hd : (2 : ℤ)^(b+L) ∣ z' * t := by
    rw [← det, hz, ← mul_assoc, ← pow_add]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  rw [ht, pow_add, mul_left_comm z'] at hd
  have rem := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ)^b ≠ 0)).mp hd
  rw [mul_comm] at rem
  exact last (Int.prime_two.pow_dvd_of_dvd_mul_left _ odd rem)

/-- Cancel the entire common power of two modulo a power of three. -/
theorem normalize {H x r b c : ℕ} {t z A B : ℤ}
    (congr : (3 : ℤ)^r ∣ 2^(H+x) * t - z)
    (ht : t = 2^b * B) (hz : z = 2^c * A) (fits : c ≤ x+b) :
    (3 : ℤ)^r ∣ 2^(H+(x+b-c)) * B - A := by
  have eq : 2^(H+x) * t - z = 2^c * (2^(H+(x+b-c)) * B - A) := by
    rw [ht, hz, mul_sub, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      show H+x+b = c+(H+(x+b-c)) by omega]
  rw [eq] at congr
  exact Int.prime_three.pow_dvd_of_dvd_mul_left _
    (fun h => (by decide : ¬ (3 : ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)) congr

/-- Normalize assuming the initial position can absorb the extra twos.
This version allows a general upper bound L on the final valuation. -/
theorem slope_of_le {H x r e L b c : ℕ} {t z t' z' A B : ℤ}
    (congr : (3 : ℤ)^r ∣ 2^(H+x) * t - z)
    (ht : t = 2^b * B) (hz : z = 2^c * A) (odd : ¬ (2 : ℤ) ∣ B)
    (xe : x ≤ e) (fits : c ≤ x+b) (det : 2^(e-x) * z * t' = z' * t)
    (last : ¬ (2 : ℤ)^L ∣ z') :
    e < x+b-c+L ∧ (3 : ℤ)^r ∣ 2^(H+(x+b-c)) * B - A := by
  have bound := position xe ht hz odd det last
  exact ⟨by omega, normalize congr ht hz fits⟩

/-- The last block starts at e−L. The normalized position is strictly
later. In particular the subtraction defining this position is exact. -/
theorem slope {H x r e L b c : ℕ} {t z t' z' A B : ℤ}
    (congr : (3 : ℤ)^r ∣ 2^(H+x) * t - z)
    (ht : t = 2^b * B) (hz : z = 2^c * A) (odd : ¬ (2 : ℤ) ∣ B)
    (xe : x ≤ e) (le : L ≤ e) (det : 2^(e-x) * z * t' = z' * t)
    (last : ¬ (2 : ℤ)^L ∣ z') :
    c < x+b ∧ e < x+b-c+L ∧ (3 : ℤ)^r ∣ 2^(H+(x+b-c)) * B - A := by
  have bound := position xe ht hz odd det last
  exact ⟨by omega, by omega, normalize congr ht hz (by omega)⟩

/-- Choose the signed odd factors canonically using multiplicities. -/
theorem extract {H x r e L : ℕ} {t z t' z' : ℤ}
    (congr : (3 : ℤ)^r ∣ 2^(H+x) * t - z)
    (ht : t ≠ 0) (hz : z ≠ 0) (xe : x ≤ e) (le : L ≤ e)
    (det : 2^(e-x) * z * t' = z' * t)
    (last : ¬ (2 : ℤ)^L ∣ z') :
    ∃ (J : ℕ) (A B : ℤ), ¬ (2 : ℤ) ∣ A ∧ ¬ (2 : ℤ) ∣ B ∧
      t = 2^(multiplicity 2 t) * B ∧ z = 2^(multiplicity 2 z) * A ∧
      J + multiplicity 2 z = x + multiplicity 2 t ∧ e < J+L ∧
      (2 : ℤ)^J ≤ 2^x * |t| ∧ (3 : ℤ)^r ∣ 2^(H+J) * B - A := by
  obtain ⟨A, ha, oa⟩ :=
    (Int.prime_two.finiteMultiplicity_iff_ne_zero.mpr hz).exists_eq_pow_mul_and_not_dvd
  obtain ⟨B, hb, ob⟩ :=
    (Int.prime_two.finiteMultiplicity_iff_ne_zero.mpr ht).exists_eq_pow_mul_and_not_dvd
  obtain ⟨hc, low, rel⟩ := slope congr hb ha ob xe le det last
  refine ⟨x + multiplicity 2 t - multiplicity 2 z, A, B, oa, ob,
    hb, ha, by omega, low, ?_, rel⟩
  have mag : (2 : ℤ)^(multiplicity 2 t) ≤ |t| :=
    Int.le_of_dvd (abs_pos.mpr ht) ((dvd_abs _ _).mpr ⟨B, hb⟩)
  calc
    _ ≤ (2 : ℤ)^(x + multiplicity 2 t) :=
      pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)
    _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_left mag (by positivity)

#print axioms slope_of_le
#print axioms slope
#print axioms extract

end CollatzConjecture.FitsBinarySlope

/-!
# Size of the integer label

A short binary description of the recovered suffix. No logarithms
are needed for this finite form of the estimate.
-/

namespace CollatzConjecture.FitsBinaryRange
open FitsBinarySuffix Finset

/-- Multiply through by 2^J to avoid division or rounding. -/
theorem bound {r k J N x M : ℕ} {A B C d u R : ℤ} {w : List Bool}
    (size : J+k = N) (scale : (2:ℤ)^N ≤ 3^r) (code : Code r k A B C u d w)
    (lift : |u| ≤ (3:ℤ)^M)
    (ca : |A| ≤ R * 2^x) (cb : |B| * 2^J ≤ 2^x * (3:ℤ)^M)
    (pw : |P w d| ≤ R * 2^N) :
    |C| * 2^J ≤ 2 * R * 2^x * (3:ℤ)^M := by
  have rn : 0 ≤ R := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans ca) (by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℤ) < 3^r by positivity)
  calc
    _ = |C*3^r| * 2^J := by rw [abs_mul, abs_of_pos (by positivity : (0:ℤ)<3^r)]; ring
    _ = |A*2^k*u-B*P w d| * 2^J := by rw [show A*2^k*u-B*P w d=C*3^r from code]
    _ ≤ (|A*2^k*u|+|B*P w d|)*2^J :=
      mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
    _ = |A| * |u| * 2^N+(|B| * 2^J)* |P w d| := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^k), ← size, pow_add]; ring
    _ ≤ (R*2^x)*3^M*2^N + (2^x*3^M)*(R*2^N) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul ca lift (abs_nonneg _) (by positivity))
          (by positivity)
      · exact mul_le_mul cb pw (abs_nonneg _) (by positivity)
    _ = 2*R*2^x*3^M*2^N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left scale (by positivity)

theorem card {J : ℕ} {S : Finset ℤ} {L : ℤ} (pos : 0 ≤ L)
    (bd : ∀ C ∈ S, |C| * 2^J ≤ L) :
    (S.card:ℤ)*2^J ≤ 2*L+2^J := by
  let W := L/2^J
  have tw : (0:ℤ) < 2^J := by positivity
  have wn : 0 ≤ W := Int.ediv_nonneg pos tw.le
  have sub : S ⊆ Icc (-W) W := by
    intro c hc
    exact mem_Icc.mpr (abs_le.mp ((Int.le_ediv_iff_mul_le tw).mpr (bd c hc)))
  have h : (S.card:ℤ) ≤ 2*W+1 := by
    have := card_le_card sub
    rw [Int.card_Icc] at this
    omega
  have d : W * 2^J ≤ L := (Int.le_ediv_iff_mul_le tw).mp le_rfl
  linarith only [mul_le_mul_of_nonneg_right h tw.le,d]

#print axioms bound
#print axioms card
end CollatzConjecture.FitsBinaryRange

/-!
# Bounding the offset in the binary label

The gain is needed immediately before each inverse odd letter. A final
crossing and any terminal doubles appended after it are harmless.
-/

namespace CollatzConjecture.FitsBinaryGain

open FitsWindowDeterminant FitsBinarySuffix

private theorem accumulated {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {U : List Bool} {a : ℕ} {G : K}
    (gain : ∀ p s : List Bool, U = p ++ true :: s →
      (3:K)^p.count true ≤ G * 2^(a+p.length)) :
    2 * (offset U:K) ≤ (U.count true : K) * G * 2^(a+U.length) := by
  induction U using List.reverseRecOn with
  | nil => simp [offset]
  | append_singleton w b ih =>
    have prev := ih (fun p s eq => gain p (s ++ [b]) (by simp [eq]))
    cases b
    · simp [offset_append, offset, pow_succ, ← Nat.add_assoc]
      linarith only [prev]
    · have last := gain w [] rfl
      simp [offset_append, offset, pow_succ, ← Nat.add_assoc]
      linarith only [prev, last]

/-- Doubling the offset bound avoids division by two in the integers. -/
theorem offset_le {U : List Bool} {a : ℕ} {G : ℤ}
    (gain : ∀ p s : List Bool, U = p ++ true :: s →
      (3:ℤ)^p.count true ≤ G * 2^(a+p.length)) :
    2 * offset U ≤ (U.count true : ℤ) * G * 2^(a+U.length) := by
  simpa using accumulated gain

/-- The P bound also holds if gain is only controlled before odd steps. -/
theorem before_odd {U : List Bool} {M a : ℕ} {d G : ℤ}
    (cnt : U.count true ≤ 2*M) (hd : 0 ≤ d) (ha : d < 2^a) (hg : 1 ≤ G)
    (gain : ∀ p s : List Bool, U = p ++ true :: s →
      (3:ℤ)^p.count true ≤ G * 2^(a+p.length)) :
    0 ≤ P U d ∧ P U d ≤ (1+(M:ℤ)*G) * 2^(a+U.length) := by
  have nn := (offset_bounds U).1
  have cnt' : (U.count true:ℤ) ≤ 2*M := by exact_mod_cast cnt
  have scaled := mul_le_mul_of_nonneg_right cnt' (by positivity : 0 ≤ G * 2^(a+U.length))
  have base : (2:ℤ)^U.length * (1+d) ≤ 2^(a+U.length) := by
    rw [Nat.add_comm, pow_add]
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  unfold P
  exact ⟨by positivity, by linarith only [base, offset_le gain, scaled]⟩

/-- Apply the estimate to each actual prefix, including the empty word. -/
theorem prefixes {U : List Bool} {M a : ℕ} {d G : ℤ}
    (cnt : U.count true ≤ 2*M) (hd : 0 ≤ d) (ha : d < 2^a) (hg : 1 ≤ G)
    (gain : ∀ j ≤ U.length, (3:ℤ)^(U.take j).count true ≤ G * 2^(a+j)) :
    ∀ j ≤ U.length, 0 ≤ P (U.take j) d ∧
      P (U.take j) d ≤ (1+(M:ℤ)*G) * 2^(a+j) := by
  intro j hj
  have h := congrArg (List.count true) (List.take_append_drop j U)
  rw [List.count_append] at h
  have ct : (U.take j).count true ≤ 2*M := by omega
  have pre (p s : List Bool) (eq : U.take j = p ++ true :: s) :
      (3:ℤ)^p.count true ≤ G * 2^(a+p.length) := by
    have split : U = p ++ ((true :: s) ++ U.drop j) := by
      rw [← List.append_assoc, ← eq, List.take_append_drop]
    have len : p.length ≤ U.length := by rw [split, List.length_append]; omega
    have q := gain p.length len
    rwa [split, List.take_left] at q
  simpa only [List.length_take, min_eq_left hj] using before_odd ct hd ha hg pre

theorem bound {U : List Bool} {M a : ℕ} {d G : ℤ}
    (cnt : U.count true ≤ 2*M) (hd : 0 ≤ d) (ha : d < 2^a) (hg : 1 ≤ G)
    (gain : ∀ j ≤ U.length, (3:ℤ)^(U.take j).count true ≤ G * 2^(a+j)) :
    0 ≤ P U d ∧ P U d ≤ (1+(M:ℤ)*G) * 2^(a+U.length) := by
  simpa using prefixes cnt hd ha hg gain U.length le_rfl

/-- A real threshold R with the factor 3/2 allowed at a crossing.
The cap 1.26 M implies the simpler hypothesis on the odd count. -/
theorem real_bound {U : List Bool} {M a : ℕ} {d : ℤ} {R : ℝ}
    (hm : 1 ≤ M) (cnt : 3*U.count true ≤ 4*M)
    (hd : 0 ≤ d) (ha : d < 2^a) (hg : 1 ≤ R)
    (gain : ∀ p s : List Bool, U = p ++ true :: s →
      (3:ℝ)^p.count true ≤ (3/2 * R) * 2^(a+p.length)) :
    0 ≤ P U d ∧ (P U d:ℝ) ≤ 2*M*R*2^(a+U.length) := by
  have ct : 3*(U.count true:ℝ) ≤ 4*M := by exact_mod_cast cnt
  have scaled := mul_le_mul_of_nonneg_right ct (by positivity : 0 ≤ R * 2^(a+U.length))
  have mr : (1:ℝ) ≤ M*R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) hg
  have scale := mul_le_mul_of_nonneg_right mr (by positivity : (0:ℝ) ≤ 2^(a+U.length))
  have base : (2:ℝ)^U.length * (1+(d:ℝ)) ≤ 2^(a+U.length) := by
    rw [Nat.add_comm, pow_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show 1+d ≤ (2:ℤ)^a by omega))
      (by positivity)
  have nn := (offset_bounds U).1
  unfold P
  push_cast
  exact ⟨by positivity, by linarith only [base, accumulated gain, scaled, scale]⟩

#print axioms offset_le
#print axioms prefixes
#print axioms bound
#print axioms real_bound

end CollatzConjecture.FitsBinaryGain

/-!
# Congruences for partial binary suffixes

For common parameters r, k, A, B, agreement on the last ℓ ≤ k letters
implies agreement of the codes modulo 2^ℓ. Oddness of B is needed only
when inferring agreement of letters from a congruence of codes.
-/

namespace CollatzConjecture.FitsBinaryCongruence

open FitsWindowDeterminant FitsBinarySuffix

variable {r k ℓ : ℕ} {A B C D x y d e : ℤ} {p q : List Bool}

/-- The common suffix cancels after matching the odd counts before it. -/
theorem offset_dvd (le : ℓ ≤ p.length) (cnt : p.count true = q.count true)
    (tail : p.drop (p.length-ℓ) = q.drop (q.length-ℓ)) :
    (2:ℤ)^ℓ ∣ offset p - offset q := by
  have sp := List.take_append_drop (p.length-ℓ) p
  have sq := List.take_append_drop (q.length-ℓ) q
  have cp := congrArg (List.count true) sp
  have cq := congrArg (List.count true) sq
  rw [List.count_append, tail] at cp
  rw [List.count_append] at cq
  have pre : (p.take (p.length-ℓ)).count true = (q.take (q.length-ℓ)).count true :=
    by omega
  rw [← congrArg offset sp, ← congrArg offset sq, offset_append, offset_append,
    pre, ← tail, add_sub_add_right_eq_sub, ← mul_sub, List.length_drop,
    Nat.sub_sub_self le]
  exact dvd_mul_right _ _

private theorem difference (len : p.length = q.length)
    (lk : ℓ ≤ k) (le : k ≤ p.length)
    (hp : Code r k A B C x d p) (hq : Code r k A B D y e q) :
    (2:ℤ)^ℓ ∣ 3^r * (C-D) + B * (offset p - offset q) := by
  unfold Code P at hp hq
  rw [← len] at hq
  have eq : 3^r * (C-D) + B * (offset p - offset q) =
      A * 2^k * (x-y) - B * (2^p.length * (d-e)) := by
    linear_combination hq - hp
  rw [eq]
  exact dvd_sub
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ lk) _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (lk.trans le)) _) _)

/-- Matching final letters force congruent codes for every B. -/
theorem code_dvd (len : p.length = q.length) (lk : ℓ ≤ k) (le : k ≤ p.length)
    (cnt : p.count true = q.count true)
    (hp : Code r k A B C x d p) (hq : Code r k A B D y e q)
    (tail : p.drop (p.length-ℓ) = q.drop (q.length-ℓ)) :
    (2:ℤ)^ℓ ∣ C-D := by
  have rem := (dvd_add_left (dvd_mul_of_dvd_right
    (offset_dvd (lk.trans le) cnt tail) B)).mp (difference len lk le hp hq)
  exact Int.prime_two.pow_dvd_of_dvd_mul_left _
    (fun h => (by decide : ¬ (2:ℤ) ∣ 3) (Int.prime_two.dvd_of_dvd_pow h)) rem

/-- For odd B, congruence of the codes recovers the corresponding suffix. -/
theorem code_iff (odd : ¬ (2:ℤ) ∣ B) (len : p.length = q.length)
    (lk : ℓ ≤ k) (le : k ≤ p.length) (cnt : p.count true = q.count true)
    (hp : Code r k A B C x d p) (hq : Code r k A B D y e q) :
    (2:ℤ)^ℓ ∣ C-D ↔ p.drop (p.length-ℓ) = q.drop (q.length-ℓ) := by
  refine ⟨fun hd => ?_, code_dvd len lk le cnt hp hq⟩
  have rem := (dvd_add_right (dvd_mul_of_dvd_right hd _)).mp (difference len lk le hp hq)
  obtain ⟨u,v,s,rfl,rfl,hs⟩ := common len (lk.trans le) cnt
    (Int.prime_two.pow_dvd_of_dvd_mul_left _ odd rem)
  simp [List.length_append, hs]

/-- The diameter condition rules out distinct codes without oddness. -/
theorem code_eq (len : p.length = q.length) (lk : ℓ ≤ k) (le : k ≤ p.length)
    (cnt : p.count true = q.count true)
    (hp : Code r k A B C x d p) (hq : Code r k A B D y e q)
    (tail : p.drop (p.length-ℓ) = q.drop (q.length-ℓ))
    (small : |C-D| < 2^ℓ) : C = D := by
  have hd := code_dvd len lk le cnt hp hq tail
  exact sub_eq_zero.mp (abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt
    (abs_nonneg _) small ((dvd_abs _ _).mpr hd)))

theorem recover (odd : ¬ (2:ℤ) ∣ B) (len : p.length = q.length)
    (lk : ℓ ≤ k) (le : k ≤ p.length) (cnt : p.count true = q.count true)
    (hp : Code r k A B C x d p) (hq : Code r k A B D y e q)
    (tail : p.drop (p.length-ℓ) = q.drop (q.length-ℓ))
    (small : |C-D| < 2^ℓ) :
    C = D ∧ p.drop (p.length-k) = q.drop (q.length-k) := by
  obtain rfl := code_eq len lk le cnt hp hq tail small
  exact ⟨rfl, FitsBinarySuffix.recover odd len le cnt hp hq⟩

#print axioms code_dvd
#print axioms code_iff
#print axioms code_eq
#print axioms recover

end CollatzConjecture.FitsBinaryCongruence

/-!
# Counting a shortened suffix

A common suffix of length m fixes a single congruence class of labels
modulo 2^m. The diameter in that class bounds the number of labels.
-/

namespace CollatzConjecture.FitsBinarySpacing
open FitsBinarySuffix Finset

theorem interval {S : Finset ℤ} {J m : ℕ} {L : ℤ} (pos : 0 ≤ L)
    (bd : ∀ c ∈ S, |c| * 2^J ≤ L)
    (sep : ∀ c ∈ S, ∀ d ∈ S, (2:ℤ)^m ∣ c-d) :
    ((S.card:ℤ)-1) * 2^(J+m) ≤ 2*L := by
  have tj : (0:ℤ) < 2^J := by positivity
  have tm : (0:ℤ) < 2^m := by positivity
  let W := L/2^J
  have wn : 0 ≤ W := Int.ediv_nonneg pos tj.le
  have rng (c : ℤ) (hc : c ∈ S) : -W ≤ c ∧ c ≤ W :=
    abs_le.mp ((Int.le_ediv_iff_mul_le tj).mpr (bd c hc))
  have card : S.card ≤ (Icc (0:ℤ) (2*W/2^m)).card := by
    apply card_le_card_of_injOn (fun c => (c+W)/2^m)
    · intro c hc
      have := rng c hc
      exact mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) tm.le,
        (Int.le_ediv_iff_mul_le tm).mpr (le_trans
          ((Int.le_ediv_iff_mul_le tm).mp (le_refl ((c+W)/2^m))) (by omega))⟩
    · intro c hc d hd eq
      change (c+W)/2^m = (d+W)/2^m at eq
      obtain ⟨q,hq⟩ := sep c hc d hd
      have h : c+W = d+W+2^m*q := by linarith
      rw [h,Int.add_mul_ediv_left _ _ tm.ne'] at eq
      have qz : q = 0 := by omega
      rw [qz,mul_zero] at hq
      omega
  have low := Int.ediv_nonneg (show 0 ≤ 2*W by positivity) tm.le
  rw [Int.card_Icc] at card
  have h₁ : ((S.card:ℤ)-1)*2^m ≤ 2*W :=
    (Int.le_ediv_iff_mul_le tm).mp (by omega)
  have h₂ : W*2^J ≤ L := (Int.le_ediv_iff_mul_le tj).mp le_rfl
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_right h₁ tj.le,h₂]

/-- No divisibility of A or B is needed for the multiplicity bound. -/
theorem labels {S : Finset ℤ} {J m k a N r M x : ℕ} {R A B : ℤ}
    {tail : List Bool} (pos : 0 ≤ R) (size : J+k=N)
    (inside : a ≤ J) (le : m ≤ k) (scale : (2:ℤ)^N ≤ 3^r)
    (ca : |A| ≤ R*2^x) (cb : |B| * 2^J ≤ 2^x*(3:ℤ)^M)
    (records : ∀ C ∈ S, ∃ (w : List Bool) (u d : ℤ), a+w.length=N ∧ w.count true=r ∧
      w.drop (w.length-m)=tail ∧ |u| ≤ (3:ℤ)^M ∧ |P w d| ≤ R*2^N ∧ Code r k A B C u d w) :
    ((S.card:ℤ)-1) * 2^(J+m) ≤ 4*R*2^x*3^M := by
  rw [show (4:ℤ)*R*2^x*3^M = 2*(2*R*2^x*3^M) by ring]
  apply interval (by positivity)
  · intro c hc
    obtain ⟨_,_,_,_,_,_,u,pw,code⟩ := records c hc
    exact FitsBinaryRange.bound size scale code u ca cb pw
  · intro c hc d hd
    obtain ⟨p,_,_,l,h,t,_,_,c₁⟩ := records c hc
    obtain ⟨q,_,_,l',h',t',_,_,c₂⟩ := records d hd
    exact FitsBinaryCongruence.code_dvd (by omega) le (by omega) (h.trans h'.symm)
      c₁ c₂ (t.trans t'.symm)

#print axioms interval
#print axioms labels
end CollatzConjecture.FitsBinarySpacing

/-!
# A finite bound for suffixes with a lower bound on gain

A letter I receives weight 63 and a letter D receives 37. Only the
weight sum for the full alphabet is needed. No distribution of the
given words is assumed.
-/

namespace CollatzConjecture.FitsBinaryTailCost

open Finset Real

private noncomputable def wt (w : List Bool) : ℝ :=
  63 ^ w.count true * 37 ^ w.count false

private def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (words n).image (true :: ·) ∪ (words n).image (false :: ·)

private theorem mem_words {n : ℕ} {w : List Bool} (h : w.length = n) :
    w ∈ words n := by
  subst n
  induction w with
  | nil => simp [words]
  | cons a t ih =>
    cases a
    · exact mem_union_right _ (mem_image_of_mem _ ih)
    · exact mem_union_left _ (mem_image_of_mem _ ih)

private theorem total (n : ℕ) : ∑ w ∈ words n, wt w = (100:ℝ)^n := by
  induction n with
  | zero => simp [words, wt]
  | succ n ih =>
    have sep : Disjoint ((words n).image (true :: ·)) ((words n).image (false :: ·)) := by
      rw [Finset.disjoint_left]
      simp
    have inj (c : Bool) : Set.InjOn (c :: ·) (↑(words n) : Set (List Bool)) := by
      intro u _ v _ h
      simpa using h
    have hi (w : List Bool) : wt (true :: w) = 63 * wt w := by
      simp [wt, pow_succ]
      ring
    have hd (w : List Bool) : wt (false :: w) = 37 * wt w := by
      simp [wt, pow_succ]
      ring
    rw [words, sum_union sep, sum_image (inj true), sum_image (inj false)]
    simp only [hi, hd, ← Finset.mul_sum, ih, pow_succ]
    ring

private theorem ratio : 0.6309 * log 3 ≤ log 2 := by
  have hn : (3:ℕ)^6309 ≤ 2^10000 := by decide +kernel
  have hr : (3:ℝ)^6309 ≤ 2^10000 := by exact_mod_cast hn
  have h := log_le_log (by positivity) hr
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith only [h]

private theorem price : log 100 ≤
    0.5994 * log 3 + 0.6309 * log 63 + 0.3691 * log 37 := by
  have hn : (100:ℕ)^10000 ≤ 3^5994 * 63^6309 * 37^3691 := by decide +kernel
  have hr : (100:ℝ)^10000 ≤ 3^5994 * 63^6309 * 37^3691 := by exact_mod_cast hn
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at h
  norm_num at h
  linarith only [h]

private theorem slack : 0.6309 * (log 63 - log 37) ≤ 0.3057 * log 3 := by
  have hn : (63:ℕ)^6309 ≤ 3^3057 * 37^6309 := by decide +kernel
  have hr : (63:ℝ)^6309 ≤ 3^3057 * 37^6309 := by exact_mod_cast hn
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  norm_num at h
  linarith only [h]

theorem odds {k i : ℕ} {s : ℝ} (gain : (2:ℝ)^k ≤ 2^s * 3^i) :
    0.6309 * ((k:ℝ)-s) ≤ i := by
  have h := log_le_log (by positivity) gain
  rw [log_pow, log_mul (by positivity) (by positivity), log_rpow (by norm_num),
    log_pow] at h
  apply le_of_mul_le_mul_right _ (show 0 < log 2 by exact log_pos (by norm_num))
  linarith only [h, mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg i)]

private theorem cost {w : List Bool} {k : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (len : w.length = k) (gain : (2:ℝ)^k ≤ 2^s * 3^w.count true) :
    (100:ℝ)^k ≤ (3:ℝ)^(0.5994*(k:ℝ) + 0.3057*s) * wt w := by
  have high : 0 ≤ log 63 - log 37 := sub_nonneg.mpr
    (log_le_log (by norm_num) (by norm_num))
  have count : (w.count true:ℝ) + w.count false = k := by
    exact_mod_cast (List.count_true_add_count_false w).trans len
  unfold wt
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_mul (by positivity) (by positivity), log_rpow (by norm_num),
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  linarith only [mul_le_mul_of_nonneg_left price (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left slack hs, mul_le_mul_of_nonneg_right (odds gain) high,
    congrArg (· * log 37) count]

/-- The exponent allows an arbitrary nonnegative real loss in bits. -/
theorem sharp_real {F : Finset (List Bool)} {k : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (len : ∀ w ∈ F, w.length = k)
    (gain : ∀ w ∈ F, (2:ℝ)^k ≤ 2^s * 3^w.count true) :
    (F.card:ℝ) ≤ (3:ℝ)^(0.5994*(k:ℝ) + 0.3057*s) := by
  have sub : F ⊆ words k := fun w hw => mem_words (len w hw)
  have mass : ∑ w ∈ F, wt w ≤ (100:ℝ)^k := by
    refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans_eq (total k)
    intros
    unfold wt
    positivity
  apply le_of_mul_le_mul_right _ (show 0 < (100:ℝ)^k by positivity)
  calc
    _ = ∑ _w ∈ F, (100:ℝ)^k := by simp
    _ ≤ ∑ w ∈ F, (3:ℝ)^(0.5994*(k:ℝ) + 0.3057*s) * wt w :=
      sum_le_sum fun w hw => cost hs (len w hw) (gain w hw)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left mass (by positivity)

theorem count_real {F : Finset (List Bool)} {k : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (len : ∀ w ∈ F, w.length = k)
    (gain : ∀ w ∈ F, (2:ℝ)^k ≤ 2^s * 3^w.count true) :
    (F.card:ℝ) ≤ (3:ℝ)^(0.6*(k:ℝ) + 0.31*s) := by
  refine (sharp_real hs len gain).trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  linarith only [hs, Nat.cast_nonneg (α := ℝ) k]

theorem count {F : Finset (List Bool)} {k s : ℕ}
    (len : ∀ w ∈ F, w.length = k)
    (gain : ∀ w ∈ F, (2:ℕ)^k ≤ 2^s * 3^w.count true) :
    (F.card:ℝ) ≤ (3:ℝ)^(0.6*(k:ℝ) + 0.31*s) := by
  refine count_real (Nat.cast_nonneg s) len fun w hw => ?_
  rw [Real.rpow_natCast]
  exact_mod_cast gain w hw

#print axioms count
#print axioms sharp_real

end CollatzConjecture.FitsBinaryTailCost

/-!
# A uniform family of integer labels

The input is the endpoint determinant of one changing record.
The resulting position and odd multiplier apply to all other records
with the same modulus and total length. R bounds the normalized
offsets by an integer. In the real-rate application one can round R up.
-/

namespace CollatzConjecture.FitsBinaryFamily
open FitsBinarySuffix FitsBinaryRange

def Record (H N a M r : ℕ) (R u d : ℤ) (w : List Bool) : Prop :=
  a+w.length = N ∧ w.count true = r ∧ |u| ≤ (3:ℤ)^M ∧
  (3:ℤ)^r ∣ 2^(H+N)*u-P w d ∧ |P w d| ≤ R*2^N

theorem family {H N a M r e L x : ℕ} {R t z t' z' : ℤ}
    (pos : 0 ≤ R) (congr : (3:ℤ)^r ∣ 2^(H+x)*t-z)
    (ht : t ≠ 0) (hz : z ≠ 0) (xe : x ≤ e) (endPos : a+L ≤ e)
    (det : 2^(e-x)*z*t' = z'*t) (last : ¬ (2:ℤ)^L ∣ z')
    (lo : 2^x * (3:ℤ)^M ≤ 2^N) (hi : (2:ℤ)^N ≤ 3^r)
    (sm : |t| < (3:ℤ)^M) (sd : |z| ≤ R*2^x) :
    ∃ (J : ℕ) (A B : ℤ) (S : Finset ℤ), a < J ∧ J ≤ N ∧ e < J+L ∧
      (¬ (2:ℤ) ∣ B) ∧ |A| ≤ R*2^x ∧ |B| * 2^J ≤ 2^x*(3:ℤ)^M ∧
      (2:ℤ)^J ≤ 2^x*3^M ∧ (3:ℤ)^r ∣ 2^(H+J)*B-A ∧
      (∀ C ∈ S, |C| * 2^J ≤ 2*R*2^x*3^M) ∧
      (S.card:ℤ)*2^J ≤ (4*R+1)*2^x*3^M ∧
      (∀ u d w, Record H N a M r R u d w →
        ∃ C ∈ S, Code r (N-J) A B C u d w) ∧
      ∀ u v d f w w' C, Record H N a M r R u d w →
        Record H N a M r R v f w' → Code r (N-J) A B C u d w →
        Code r (N-J) A B C v f w' → w.drop (J-a) = w'.drop (J-a) := by
  obtain ⟨J,A,B,_,odd,bt,az,eq,late,mag,slope⟩ :=
    FitsBinarySlope.extract congr ht hz xe (by omega : L ≤ e) det last
  have room := mag.trans (mul_le_mul_of_nonneg_left sm.le (by positivity))
  have fits : J ≤ N := (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ)<2)).mp (room.trans lo)
  have ca : |A| ≤ R*2^x := by
    apply le_trans _ sd
    exact Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr
      (show A ∣ z by exact ⟨_, az.trans (mul_comm ..)⟩)))
  have cb : |B| * 2^J ≤ 2^x * (3:ℤ)^M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left sm.le (by positivity))
    have p : J ≤ x + multiplicity 2 t := by omega
    have h := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) p
    have ab : |t| = 2^(multiplicity 2 t) * |B| := by
      calc
        _ = |2^(multiplicity 2 t) * B| := congrArg abs bt
        _ = _ := by rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^multiplicity 2 t)]
    rw [ab]
    have m := mul_le_mul_of_nonneg_left h (abs_nonneg B)
    rw [pow_add] at m
    convert m using 1
    ring
  let W := 2*R*2^x*3^M
  let S := Finset.Icc (-(W/2^J)) (W/2^J)
  have inside (C : ℤ) : C ∈ S ↔ |C| * 2^J ≤ W := by
    unfold S
    rw [Finset.mem_Icc,← abs_le,Int.le_ediv_iff_mul_le (by positivity)]
  refine ⟨J,A,B,S,by omega,fits,late,odd,ca,cb,room,slope,fun C h => (inside C).mp h,?_,?_,?_⟩
  · have h := FitsBinaryRange.card (J := J) (L := W) (S := S)
      (by unfold W; positivity) (fun C h => (inside C).mp h)
    unfold W at h
    linarith only [h,room]
  · rintro u d w ⟨len,_,hu,legal,pw⟩
    rw [← len,← Nat.add_assoc] at legal
    obtain ⟨C,c⟩ := encode (k := N-J) (by omega : J+(N-J) = a+w.length) slope legal
    exact ⟨C,(inside C).mpr (bound (by omega : J+(N-J) = N) hi c hu ca cb pw),c⟩
  · rintro u v d f w w' C ⟨l,n,_⟩ ⟨l',n',_⟩ c c'
    have h := recover odd (by omega : w.length = w'.length) (by omega) (n.trans n'.symm) c c'
    rwa [show w.length-(N-J)=J-a by omega,show w'.length-(N-J)=J-a by omega] at h

#print axioms family
end CollatzConjecture.FitsBinaryFamily

/-!
# Counting crossing records by a middle word and a shortened suffix

The code uses all N-J final letters for recovery. Only the last m of them
are stored. The number of possible labels is bounded separately for each
stored suffix, with no assumption of independence from the middle.
-/

namespace CollatzConjecture.FitsShortEncoding

open Finset FitsBinarySuffix FitsBinaryFamily

def terminal (m : ℕ) (w : List Bool) : List Bool :=
  w.drop (w.length - m)

def labelBound (J m x M : ℕ) (R : ℤ) : ℕ :=
  1 + (4 * R * 2^x * 3^M / 2^(J+m)).toNat

variable {ι δ : Type*} {U : Finset ι} {H N a r J m x M : ℕ} {A B R : ℤ}
  {w : ι → List Bool} {u d C : ι → ℤ}

/-- A label shared by two records determines their entire ordinary suffix.
The middle may be any data that, together with this suffix, identify a record. -/
theorem card [DecidableEq δ] (mid : ι → δ)
    (pos : 0 ≤ R) (inside : a ≤ J) (fits : J ≤ N) (le : m ≤ N-J)
    (scale : (2:ℤ)^N ≤ 3^r) (odd : ¬ (2:ℤ) ∣ B)
    (ca : |A| ≤ R*2^x) (cb : |B| * 2^J ≤ 2^x*(3:ℤ)^M)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (d i) (w i))
    (coded : ∀ i ∈ U, Code r (N-J) A B (C i) (u i) (d i) (w i))
    (identify : ∀ i ∈ U, ∀ j ∈ U, mid i = mid j →
      (w i).drop (J-a) = (w j).drop (J-a) → i = j) :
    U.card ≤ (U.image mid).card * (U.image (terminal m ∘ w)).card *
      labelBound J m x M R := by
  let key := fun i => (mid i, terminal m (w i))
  let keys := (U.image mid) ×ˢ (U.image (terminal m ∘ w))
  have maps : (U : Set ι).MapsTo key keys := fun i hi =>
    mem_product.mpr ⟨mem_image_of_mem mid hi, mem_image_of_mem (terminal m ∘ w) hi⟩
  calc
    _ = ∑ p ∈ keys, (U.filter fun i => key i = p).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _ ∈ keys, labelBound J m x M R := by
      refine sum_le_sum fun p _ => ?_
      let F := U.filter fun i => key i = p
      have inj : (F : Set ι).InjOn C := by
        intro i hi j hj eq
        obtain ⟨hi,ki⟩ := mem_filter.mp hi
        obtain ⟨hj,kj⟩ := mem_filter.mp hj
        apply identify i hi j hj (congrArg Prod.fst (ki.trans kj.symm))
        obtain ⟨li,ni,_⟩ := records i hi
        obtain ⟨lj,nj,_⟩ := records j hj
        have ci := coded i hi
        rw [eq] at ci
        have h := recover odd (by omega : (w i).length = (w j).length)
          (by omega) (ni.trans nj.symm) ci (coded j hj)
        rwa [show (w i).length-(N-J) = J-a by omega,
          show (w j).length-(N-J) = J-a by omega] at h
      have bound := FitsBinarySpacing.labels (S := F.image C) (tail := p.2)
        pos (by omega : J + (N-J) = N) inside le scale ca cb (by
          intro c hc
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
          obtain ⟨hi,ki⟩ := mem_filter.mp hi
          obtain ⟨len,cnt,hu,_,pw⟩ := records i hi
          exact ⟨w i,u i,d i,len,cnt,congrArg Prod.snd ki,hu,pw,coded i hi⟩)
      rw [card_image_of_injOn inj] at bound
      have q := (Int.le_ediv_iff_mul_le (by positivity : (0:ℤ) < 2^(J+m))).mpr bound
      change F.card ≤ labelBound J m x M R
      unfold labelBound
      omega
    _ = _ := by simp [keys]

/-- For the paper's choice of m the next power of two exceeds 2^x 3^M. -/
theorem labelBound_le (pos : 0 ≤ R) (next : 2^x*(3:ℤ)^M ≤ 2^(J+m+1)) :
    labelBound J m x M R ≤ 1 + 8 * R.toNat := by
  rw [pow_succ] at next
  have h : 4 * R * 2^x * 3^M / 2^(J+m) ≤ 8 * R := by
    apply (Int.ediv_le_of_le_mul (by positivity : (0:ℤ) < 2^(J+m)))
    linarith only [mul_le_mul_of_nonneg_left next (by positivity : 0 ≤ 4*R)]
  unfold labelBound
  omega

/-- The integer formulation of m = floor(x + M log₂ 3 - J). -/
theorem exists_length (room : (2:ℤ)^J ≤ 2^x*3^M) (lo : 2^x * (3:ℤ)^M ≤ 2^N) :
    ∃ m : ℕ, m ≤ N-J ∧ (2:ℤ)^(J+m) ≤ 2^x*3^M ∧ 2^x*(3:ℤ)^M < 2^(J+m+1) := by
  let D := (2:ℕ)^x * 3^M
  have small : 2^J ≤ D := by unfold D; exact_mod_cast room
  have large : D ≤ 2^N := by unfold D; exact_mod_cast lo
  have pos : D ≠ 0 := by unfold D; positivity
  have low := Nat.pow_log_le_self 2 pos
  have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
  have start : J ≤ Nat.log 2 D := (Nat.le_log_iff_pow_le (by decide) pos).mpr small
  have stop : Nat.log 2 D ≤ N :=
    (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (low.trans large)
  refine ⟨Nat.log 2 D - J, by omega, ?_⟩
  rw [Nat.add_sub_of_le start]
  change (2:ℤ)^(Nat.log 2 D) ≤ 2^x*3^M ∧ 2^x*(3:ℤ)^M < 2^((Nat.log 2 D).succ)
  unfold D at *
  exact_mod_cast And.intro low high

/-- The stored middle consists of augmented positions [x-1, J). -/
def middle (x J : ℕ) (v : List Bool) : List Bool :=
  (v.drop (x-1)).take (J-(x-1))

/-- Apply the count directly to the common slope. The initial change of
minimal length supplies the last hypothesis, injectivity after deleting x-1 bits.
The artificial digits may occupy part of the stored middle. -/
theorem of_slope {digits : ι → List Bool}
    (pos : 0 ≤ R) (inside : a ≤ J) (fits : J ≤ N) (cut : x-1 ≤ J)
    (le : m ≤ N-J) (next : 2^x*(3:ℤ)^M ≤ 2^(J+m+1))
    (scale : (2:ℤ)^N ≤ 3^r) (odd : ¬ (2:ℤ) ∣ B)
    (ca : |A| ≤ R*2^x) (cb : |B| * 2^J ≤ 2^x*(3:ℤ)^M)
    (slope : (3:ℤ)^r ∣ 2^(H+J)*B-A)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (d i) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (delete : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop (x-1))) :
    U.card ≤ (U.image fun i => middle x J (digits i ++ w i)).card *
      (U.image (terminal m ∘ w)).card * (1 + 8 * R.toNat) := by
  have codes : ∀ i ∈ U, ∃ c, Code r (N-J) A B c (u i) (d i) (w i) := by
    intro i hi
    obtain ⟨len,_,_,legal,_⟩ := records i hi
    rw [← len, ← Nat.add_assoc] at legal
    exact encode (by omega : J + (N-J) = a + (w i).length) slope legal
  choose! C coded using codes
  have assemble (i : ι) (hi : i ∈ U) : (digits i ++ w i).drop (x-1) =
      middle x J (digits i ++ w i) ++ (w i).drop (J-a) := by
    have h := List.take_append_drop (J-(x-1)) ((digits i ++ w i).drop (x-1))
    rw [List.drop_drop, Nat.add_sub_of_le cut, List.drop_append (i := J),
      List.drop_eq_nil_of_le ((width i hi).le.trans inside), width i hi, List.nil_append] at h
    exact h.symm
  refine le_trans (card (fun i => middle x J (digits i ++ w i)) pos inside fits le
    scale odd ca cb records coded ?_) (Nat.mul_le_mul_left _ (labelBound_le pos next))
  intro i hi j hj same rest
  apply delete hi hj
  change (digits i ++ w i).drop (x-1) = (digits j ++ w j).drop (x-1)
  rw [assemble i hi, assemble j hj, same, rest]

/-- An endpoint determinant for one changing pair suffices for the whole class.
The last change begins at or after x-1. Both the slope position and terminal
length are chosen uniformly, without assuming either in the deletion test. -/
theorem of_determinant {digits : ι → List Bool} {e L : ℕ} {t z t' z' : ℤ}
    (pos : 0 ≤ R) (congr : (3:ℤ)^r ∣ 2^(H+x)*t-z)
    (ht : t ≠ 0) (hz : z ≠ 0) (gap : x+L-1 ≤ e) (endPos : a+L ≤ e)
    (det : 2^(e-x)*z*t' = z'*t) (last : ¬ (2:ℤ)^L ∣ z')
    (lo : 2^x * (3:ℤ)^M ≤ 2^N) (hi : (2:ℤ)^N ≤ 3^r)
    (sm : |t| < (3:ℤ)^M) (sd : |z| ≤ R*2^x)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (d i) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (delete : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop (x-1))) :
    ∃ J m : ℕ, a < J ∧ x ≤ J ∧ J ≤ N ∧ e < J+L ∧ m ≤ N-J ∧
      (2:ℤ)^(J+m) ≤ 2^x*3^M ∧ 2^x*(3:ℤ)^M < 2^(J+m+1) ∧
      U.card ≤ (U.image fun i => middle x J (digits i ++ w i)).card *
        (U.image (terminal m ∘ w)).card * (1 + 8 * R.toNat) := by
  have nonempty : L ≠ 0 := by intro h; simp [h] at last
  obtain ⟨J,A,B,_,inside,fits,late,odd,ca,cb,room,slope,_⟩ :=
    FitsBinaryFamily.family pos congr ht hz (by omega : x ≤ e) endPos det last lo hi sm sd
  obtain ⟨m,le,low,high⟩ := exists_length room lo
  exact ⟨J,m,inside,by omega,fits,late,le,low,high,
    of_slope pos inside.le fits (by omega) le high.le hi odd ca cb slope records width delete⟩

#print axioms card
#print axioms labelBound_le
#print axioms exists_length
#print axioms of_slope
#print axioms of_determinant

end CollatzConjecture.FitsShortEncoding

/-!
# Counting middle strings with an unrestricted binary prefix

Every free initial digit contributes at most one false letter. Thus the
combined budget bounds the false count of the full word, including those
digits. This remains valid when the budget exceeds the word length.
-/

namespace CollatzConjecture.FitsBinaryMiddleCost

open Finset

private noncomputable def wt (P : ℝ) (w : List Bool) : ℝ :=
  P ^ w.count true * (1-P) ^ w.count false

private def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (words n).image (true :: ·) ∪ (words n).image (false :: ·)

private theorem mem_words {n : ℕ} {w : List Bool} (h : w.length = n) :
    w ∈ words n := by
  subst n
  induction w with
  | nil => simp [words]
  | cons a t ih =>
    cases a
    · exact mem_union_right _ (mem_image_of_mem _ ih)
    · exact mem_union_left _ (mem_image_of_mem _ ih)

private theorem total (P : ℝ) (n : ℕ) : ∑ w ∈ words n, wt P w = 1 := by
  induction n with
  | zero => simp [words, wt]
  | succ n ih =>
    have sep : Disjoint ((words n).image (true :: ·)) ((words n).image (false :: ·)) := by
      rw [Finset.disjoint_left]
      simp
    have inj (c : Bool) : Set.InjOn (c :: ·) (↑(words n) : Set (List Bool)) := by
      intro u _ v _ h
      simpa using h
    have hi (w : List Bool) : wt P (true :: w) = P * wt P w := by
      simp [wt, pow_succ]
      ring
    have hd (w : List Bool) : wt P (false :: w) = (1-P) * wt P w := by
      simp [wt, pow_succ]
      ring
    rw [words, sum_union sep, sum_image (inj true), sum_image (inj false)]
    simp only [hi, hd, ← Finset.mul_sum, ih]
    ring

variable {F : Finset (List Bool)} {n f b : ℕ} {P : ℝ}

/-- A single probability estimate counts all permitted false counts at once. -/
theorem by_false (lo : 1/2 ≤ P) (hi : P < 1)
    (len : ∀ w ∈ F, w.length = n) (cap : ∀ w ∈ F, w.count false ≤ b) :
    (F.card:ℝ) ≤ (P^n)⁻¹ * (P/(1-P))^b := by
  have pos : 0 < P := by linarith
  have other : 0 < 1-P := sub_pos.mpr hi
  have ratio : 1 ≤ P/(1-P) := (one_le_div other).mpr (by linarith)
  have sub : F ⊆ words n := fun w hw => mem_words (len w hw)
  have mass : ∑ w ∈ F, wt P w ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans_eq (total P n)
    intros
    unfold wt
    positivity
  have cost (w : List Bool) (hw : w ∈ F) : P^n ≤ wt P w * (P/(1-P))^b := by
    refine le_trans (b := wt P w * (P/(1-P))^w.count false) ?_
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ratio (cap w hw)) (by unfold wt; positivity))
    have h := (List.count_true_add_count_false w).trans (len w hw)
    rw [← h, pow_add, wt, mul_assoc, ← mul_pow, mul_div_cancel₀ _ other.ne']
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = ∑ _w ∈ F, P^n := by simp
    _ ≤ ∑ w ∈ F, wt P w * (P/(1-P))^b := sum_le_sum cost
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) mass

/-- The unrestricted part can even have a different length for each word. -/
theorem count_some (lo : 1/2 ≤ P) (hi : P < 1)
    (len : ∀ w ∈ F, w.length = n)
    (cap : ∀ w ∈ F, ∃ f : ℕ, f + (w.drop f).count false ≤ b) :
    (F.card:ℝ) ≤ (P^n)⁻¹ * (P/(1-P))^b := by
  refine by_false lo hi len fun w hw => ?_
  obtain ⟨f,hf⟩ := cap w hw
  have h := congrArg (List.count false) (List.take_append_drop f w)
  rw [List.count_append] at h
  have ht : (w.take f).count false ≤ f := List.count_le_length.trans (List.length_take_le f w)
  omega

theorem count (lo : 1/2 ≤ P) (hi : P < 1)
    (len : ∀ w ∈ F, w.length = n)
    (cap : ∀ w ∈ F, f + (w.drop f).count false ≤ b) :
    (F.card:ℝ) ≤ (P^n)⁻¹ * (P/(1-P))^b :=
  count_some lo hi len fun w hw => ⟨f, cap w hw⟩

/-- In the subtraction form, f ≤ b prevents truncation from freeing extra bits. -/
theorem count_sub (lo : 1/2 ≤ P) (hi : P < 1) (fb : f ≤ b)
    (len : ∀ w ∈ F, w.length = n)
    (cap : ∀ w ∈ F, (w.drop f).count false ≤ b-f) :
    (F.card:ℝ) ≤ (P^n)⁻¹ * (P/(1-P))^b := by
  refine count (f := f) lo hi len fun w hw => ?_
  have := cap w hw
  omega

#print axioms count
#print axioms count_sub
#print axioms count_some

end CollatzConjecture.FitsBinaryMiddleCost

/-!
# Terminal gain and the number of stored suffixes

The artificial digits affect the gain at the cut and at the end by the
same factor. The stored suffix consists entirely of ordinary letters.
-/

namespace CollatzConjecture.FitsBinaryTerminalGain

open Finset FitsShortEncoding FitsBinaryFamily

/-- Cancel the gain denominator at the cut immediately before the last m letters. -/
theorem gain {a m : ℕ} {w : List Bool} {s : ℝ}
    (le : m ≤ w.length)
    (scale : (2:ℝ)^(a+w.length) ≤ 3^w.count true)
    (cap : ∀ j ≤ w.length, (3:ℝ)^(w.take j).count true ≤ 2^s * 2^(a+j)) :
    (2:ℝ)^m ≤ 2^s * 3^(terminal m w).count true := by
  let j := w.length - m
  have cnt : (w.take j).count true + (terminal m w).count true = w.count true := by
    rw [← List.count_append]
    exact congrArg (List.count true) (List.take_append_drop j w)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(a+j) by positivity)
  calc
    _ = (2:ℝ)^(a+w.length) := by rw [← pow_add, Nat.add_assoc, Nat.sub_add_cancel le]
    _ ≤ 3^w.count true := scale
    _ = 3^(w.take j).count true * 3^(terminal m w).count true := by rw [← pow_add, cnt]
    _ ≤ (2^s * 2^(a+j)) * 3^(terminal m w).count true :=
      mul_le_mul_of_nonneg_right (cap j (Nat.sub_le _ _)) (by positivity)
    _ = _ := by rw [mul_comm (2^s : ℝ), mul_assoc]

variable {ι : Type*} {U : Finset ι} {w : ι → List Bool} {a m : ℕ} {s : ℝ}

/-- Count distinct terminal strings even when multiple records have the same suffix. -/
theorem card (hs : 0 ≤ s)
    (le : ∀ i ∈ U, m ≤ (w i).length)
    (scale : ∀ i ∈ U, (2:ℝ)^(a+(w i).length) ≤ 3^(w i).count true)
    (cap : ∀ i ∈ U, ∀ j ≤ (w i).length,
      (3:ℝ)^((w i).take j).count true ≤ 2^s * 2^(a+j)) :
    ((U.image (terminal m ∘ w)).card : ℝ) ≤ (3:ℝ)^(0.5994*(m:ℝ) + 0.3057*s) := by
  apply FitsBinaryTailCost.sharp_real hs
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    simp only [Function.comp_apply, terminal, List.length_drop, Nat.sub_sub_self (le i hi)]
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact gain (le i hi) (scale i hi) (cap i hi)

/-- Use the same record and scale hypotheses as the shortened encoding. -/
theorem of_records {H N M r J : ℕ} {R : ℤ} {u d : ι → ℤ}
    (hs : 0 ≤ s) (inside : a ≤ J) (le : m ≤ N-J)
    (scale : (2:ℤ)^N ≤ 3^r)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (d i) (w i))
    (cap : ∀ i ∈ U, ∀ j ≤ (w i).length,
      (3:ℝ)^((w i).take j).count true ≤ 2^s * 2^(a+j)) :
    ((U.image (terminal m ∘ w)).card : ℝ) ≤ (3:ℝ)^(0.5994*(m:ℝ) + 0.3057*s) := by
  refine card hs ?_ ?_ cap
  · intro i hi
    have len := (records i hi).1
    omega
  · intro i hi
    obtain ⟨len, cnt, _⟩ := records i hi
    rw [len, cnt]
    exact_mod_cast scale

#print axioms gain
#print axioms card
#print axioms of_records

end CollatzConjecture.FitsBinaryTerminalGain

/-!
# Product count of the crossing records

The two costs are applied separately to the image of the middle and
the image of the shortened terminal string. The bound on the number
of labels per shortened string was proved using the endpoint identity.
-/

namespace CollatzConjecture.CrossProduct
open FitsShortEncoding FitsBinaryFamily Finset

variable {ι : Type*} {U : Finset ι} {H N a r x M : ℕ} {R : ℤ}
  {w digits : ι → List Bool} {u d : ι → ℤ}

private theorem piece {v : List Bool} {i n : ℕ} :
    ((v.drop i).take n).count false ≤ v.count false := by
  have h₁ := congrArg (List.count false) (List.take_append_drop i v)
  have h₂ := congrArg (List.count false) (List.take_append_drop n (v.drop i))
  rw [List.count_append] at h₁ h₂
  omega

theorem middle_cost {P : ℝ} {J : ℕ} (low : 1/2 ≤ P) (high : P < 1)
    (fits : J ≤ N)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (d i) (w i))
    (width : ∀ i ∈ U, (digits i).length = a) :
    ((U.image fun i => middle x J (digits i ++ w i)).card:ℝ) ≤
      (P^(J-(x-1)))⁻¹ * (P/(1-P))^(N-r) := by
  apply FitsBinaryMiddleCost.by_false low high
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have l := (records i hi).1
    rw [middle,List.length_take,List.length_drop,List.length_append,width i hi,l]
    omega
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨len,cnt,_⟩ := records i hi
    refine piece.trans ?_
    rw [List.count_append]
    have hc : (digits i).count false ≤ a := (List.count_le_length).trans (width i hi).le
    have := List.count_true_add_count_false (w i)
    omega

theorem product {e L : ℕ} {t z t' z' : ℤ} {P s : ℝ}
    (pos : 0 ≤ R) (congr : (3:ℤ)^r ∣ 2^(H+x)*t-z)
    (ht : t ≠ 0) (hz : z ≠ 0) (gap : x+L-1 ≤ e) (endPos : a+L ≤ e)
    (det : 2^(e-x)*z*t' = z'*t) (last : ¬ (2:ℤ)^L ∣ z')
    (lo : 2^x * (3:ℤ)^M ≤ 2^N) (hi : (2:ℤ)^N ≤ 3^r)
    (sm : |t| < (3:ℤ)^M) (sd : |z| ≤ R*2^x)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (d i) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (delete : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop (x-1)))
    (low : 1/2 ≤ P) (high : P < 1) (hs : 0 ≤ s)
    (cap : ∀ i ∈ U, ∀ j ≤ (w i).length,
      (3:ℝ)^((w i).take j).count true ≤ 2^s * 2^(a+j)) :
    ∃ J m : ℕ, x ≤ J ∧ (2:ℤ)^(J+m) ≤ 2^x*3^M ∧
      (U.card:ℝ) ≤ (P^(J-(x-1)))⁻¹ * (P/(1-P))^(N-r) *
        (3:ℝ)^(0.5994*(m:ℝ)+0.3057*s) * (1+8*(R.toNat:ℝ)) := by
  obtain ⟨J,m,inside,xJ,fits,_,le,small,_,count⟩ :=
    of_determinant pos congr ht hz gap endPos det last lo hi sm sd records width delete
  have mid := middle_cost (x := x) low high fits records width
  have tail := FitsBinaryTerminalGain.of_records hs inside.le le hi records cap
  refine ⟨J,m,xJ,small,?_⟩
  have start := Nat.cast_le (α := ℝ) |>.mpr count
  push_cast at start
  have pp : 0 < P := by linarith
  have np : 0 < 1-P := by linarith
  exact start.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul mid tail (by positivity) (by positivity)) (by positivity))

#print axioms middle_cost
#print axioms product
end CollatzConjecture.CrossProduct

/-!
# Logarithmic cost of the middle and terminal words

Only the positive probability factors are converted to logarithms. The
record count and the external factor may both vanish.
-/

namespace CollatzConjecture.CrossLog

noncomputable def lam : ℝ := Real.log 3 / Real.log 2
noncomputable def beta : ℝ := lam - 1
noncomputable def alpha : ℝ := Real.log 2 / Real.log 3
noncomputable def c (P : ℝ) : ℝ := -Real.log P / Real.log 3

theorem middle {P : ℝ} (hp : 0 < P) (hp1 : P < 1) (n b : ℕ) :
    (P^n)⁻¹ * (P/(1-P))^b =
      (3:ℝ)^(c P * (n:ℝ) + (c (1-P) - c P) * (b:ℝ)) := by
  have hq : 0 < 1-P := sub_pos.mpr hp1
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h : 0 < (P^n)⁻¹ * (P/(1-P))^b := by positivity
  rw [← Real.exp_log h, Real.log_mul (by positivity) (by positivity),
    Real.log_inv, Real.log_pow, Real.log_pow, Real.log_div hp.ne' hq.ne',
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3)]
  congr 1
  unfold c
  field_simp
  ring

/-- The middle price covers the shorter terminal word when c P ≥ 0.5994. -/
theorem bound {U n m b M : ℕ} {P C s D : ℝ}
    (hP : 1 / 2 ≤ P) (hP1 : P < 1) (hD : 0 ≤ D)
    (cost : (U:ℝ) ≤ (P^n)⁻¹ * (P/(1-P))^b * (3:ℝ)^(0.5994*(m:ℝ) + 0.3057*s) * D)
    (len : (n:ℝ) + m ≤ lam*M + 1)
    (doubles : (b:ℝ) ≤ beta*C*M)
    (price : 0.5994 ≤ c P) :
    (U:ℝ) ≤ D * (3:ℝ)^((lam*c P + beta*C*(c (1-P)-c P))*M + c P + 0.3057*s) := by
  have hp : 0 < P := by linarith
  have delta : 0 ≤ c (1-P) - c P := by
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (sub_pos.mpr hP1) (by linarith)))
      (Real.log_pos (by norm_num : (1:ℝ) < 3)).le
  rw [middle hp hP1 n b, ← Real.rpow_add (by norm_num : (0:ℝ) < 3), mul_comm _ D] at cost
  refine cost.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hD)
  linarith only [mul_le_mul_of_nonneg_left len (show 0 ≤ c P by linarith only [price]),
    mul_le_mul_of_nonneg_left doubles delta,
    mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (α := ℝ) m)]

#print axioms middle
#print axioms bound

end CollatzConjecture.CrossLog

/-!
# Numerical rate for the crossing argument at excess ratio 1.31

Short rational bounds for the two letter costs follow by comparing
integer powers before taking logarithms. All three comparisons are
checked by kernel reduction.
-/

namespace CollatzConjecture.CrossNumerics

open Real

noncomputable def lam : ℝ := log 3 / log 2
noncomputable def beta : ℝ := lam - 1
noncomputable def alpha : ℝ := 1 / lam
noncomputable def c (p : ℝ) : ℝ := -log p / log 3

theorem lam_bounds : 1.584962 ≤ lam ∧ lam ≤ 1.584963 := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  unfold lam
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith only [log_two_gt_d9, log_two_lt_d9, log_three_gt_d9, log_three_lt_d9]

theorem alpha_bound : alpha ≤ 0.631 := by
  have hp : 0 < lam := by linarith only [lam_bounds.1]
  rw [alpha, div_le_iff₀ hp]
  linarith only [lam_bounds.1]

/-- Enclose the odd-letter cost between 175/291 and 261/434. -/
theorem odd_bounds : 0.601374 ≤ c 0.5165 ∧ c 0.5165 ≤ 0.601383 := by
  have hn : (1033:ℕ)^291 * 3^175 ≤ 2000^291 := by decide +kernel
  have hn' : (2000:ℕ)^434 ≤ 1033^434 * 3^261 := by decide +kernel
  have hr : (1033:ℝ)^291 * 3^175 ≤ 2000^291 := by exact_mod_cast hn
  have hr' : (2000:ℝ)^434 ≤ 1033^434 * 3^261 := by exact_mod_cast hn'
  have lo := log_le_log (by positivity) hr
  have hi := log_le_log (by positivity) hr'
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at lo hi
  norm_num at lo hi
  have hp : 0 < log 3 := log_pos (by norm_num)
  rw [c, show (0.5165:ℝ) = 1033/2000 by norm_num, log_div (by norm_num) (by norm_num),
    le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith only [lo, hi, hp]

/-- The double-letter cost is at most 170/257. -/
theorem double_bound : c (1 - 0.5165) ≤ 0.661479 := by
  have hn : (2000:ℕ)^257 ≤ 967^257 * 3^170 := by decide +kernel
  have hr : (2000:ℝ)^257 ≤ 967^257 * 3^170 := by exact_mod_cast hn
  have hi := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hi
  norm_num at hi
  have hp : 0 < log 3 := log_pos (by norm_num)
  rw [c, show (1 - 0.5165:ℝ) = 967/2000 by norm_num, log_div (by norm_num) (by norm_num),
    div_le_iff₀ hp]
  linarith only [hi, hp]

/-- The two component bounds and the combined rate with gain slack 0.00042. -/
theorem rate :
    0.5994 ≤ c 0.5165 ∧
    c 0.5165 + 0.3057 * beta ≤ 1 ∧
    lam * c 0.5165 + beta * 1.31 * (c (1 - 0.5165) - c 0.5165) +
      (alpha + 0.3057) * 0.00042 ≤ 0.99963 := by
  have hb : 0 ≤ beta := by unfold beta; linarith only [lam_bounds.1]
  have hu : beta ≤ 0.584963 := by unfold beta; linarith only [lam_bounds.2]
  have hc : 0 ≤ c 0.5165 := by linarith only [odd_bounds.1]
  have hd : c (1 - 0.5165) - c 0.5165 ≤ 0.060105 := by
    linarith only [double_bound, odd_bounds.1]
  refine ⟨by linarith only [odd_bounds.1], by linarith only [odd_bounds.2, hu], ?_⟩
  have first := mul_le_mul lam_bounds.2 odd_bounds.2 hc (by norm_num)
  have second := mul_le_mul_of_nonneg_left hd (show 0 ≤ beta * 1.31 by positivity)
  linarith only [first, second, hu, alpha_bound]

#print axioms rate

end CollatzConjecture.CrossNumerics

/-!
# A choice of weights and exponent for the four types of words
-/
namespace CollatzConjecture.CrossPlan
open CrossLog

noncomputable def critical : ℝ := lam / (2*beta)

structure Plan (C ε P ρ : ℝ) : Prop where
  low : 1 < C
  high : C ≤ 1.355
  positive : 0 ≤ ε
  minimum : 0.999 ≤ ρ
  early : 1 - 0.9*ε ≤ ρ
  bias : 1/2 ≤ P
  strict : P < 1
  tail : 0.5994 ≤ c P
  constant : c P + 0.3057 * beta ≤ 1
  rate : lam*c P + beta*C*(c (1-P)-c P) + (alpha+0.3057)*ε ≤ ρ

end CollatzConjecture.CrossPlan

/-!
# Length estimates for the crossing record

The middle starts at x-1, so its length and the stored terminal length
together cost one extra bit beyond the scale set by 3^M.
-/

namespace CollatzConjecture.CrossScale

open Real

theorem lengths {x J m M : ℕ} (hx : 1 ≤ x) (xJ : x ≤ J)
    (scale : (2:ℤ)^(J+m) ≤ 2^x * 3^M) :
    ((J-(x-1) : ℕ) : ℝ) + m ≤ (log 3 / log 2) * M + 1 := by
  have hr : (2:ℝ)^(J+m) ≤ 2^x * 3^M := by exact_mod_cast scale
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, Nat.cast_add] at h
  rw [Nat.cast_sub (by omega : x-1 ≤ J), Nat.cast_sub hx, Nat.cast_one,
    div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ (log_pos (by norm_num))]
  linarith only [h]

theorem doubles {N r M : ℕ} {C : ℝ} (scale : (2:ℤ)^N ≤ 3^r) (le : r ≤ N)
    (cap : (r:ℝ) ≤ C * M) :
    ((N-r : ℕ) : ℝ) ≤ (log 3 / log 2 - 1) * C * M := by
  have hr : (2:ℝ)^N ≤ 3^r := by exact_mod_cast scale
  have h := log_le_log (by positivity) hr
  rw [log_pow, log_pow] at h
  have pos : 0 < log 2 := log_pos (by norm_num)
  have rate : 0 ≤ log 3 / log 2 - 1 :=
    sub_nonneg.mpr ((one_le_div pos).mpr (log_le_log (by norm_num) (by norm_num)))
  rw [Nat.cast_sub le, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cap rate)
  rw [sub_mul, one_mul, div_mul_eq_mul_div]
  exact sub_le_sub ((le_div_iff₀ pos).mpr (by linarith only [h])) le_rfl

#print axioms lengths
#print axioms doubles

end CollatzConjecture.CrossScale

/-!
# Propagating a determinant across safe windows

Here e i is an exclusive end, and d i is the number of odd letters left
before the original cutoff. The adjacent estimate follows FlexSlide.lean
and requires only the arithmetic Window data.
-/

namespace CollatzConjecture.CrossChain

open FitsWindowDeterminant

private theorem vanish {a b : ℤ} (hd : a ∣ b) (hs : |b| < a) : b = 0 :=
  abs_eq_zero.mp <| Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hs
    ((dvd_abs _ _).mpr hd)

/-- A move of at most two end positions incurs a factor at most four.
The previous ternary depth incurs a factor at most three. -/
theorem adjacent {E D h d e : ℕ} {z t u v : ℤ} (hh : 2 ≤ h)
    (move : E ≤ D ∧ D ≤ E+2) (step : e ≤ d ∧ d ≤ e+1)
    (a : Window E (h-2) h d z t) (b : Window D (h-2) h e u v) :
    (2:ℤ)^(D-E)*z*v = u*t := by
  have fac : (2:ℤ)^D = 2^E*2^(D-E) := by rw [← pow_add, Nat.add_sub_of_le move.1]
  have ha : (3:ℤ)^(e+h) ∣ 2^E*t-z :=
    (pow_dvd_pow _ (Nat.add_le_add_right step.1 h)).trans a.congr
  have hd : (3:ℤ)^(e+h) ∣ 2^(D-E)*z*v-u*t := by
    rw [show 2^(D-E)*z*v-u*t = (2^D*v-u)*t - (2^E*t-z)*(2^(D-E)*v) by rw [fac]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left b.congr _) (dvd_mul_of_dvd_left ha _)
  apply sub_eq_zero.mp
  apply vanish hd
  have fp : (2:ℤ)^(D-E) ≤ 4 :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : D-E ≤ 2)
  have ht : |t| < 3^e*3 := by
    rw [← pow_succ]
    exact a.smallT.trans_le (pow_le_pow_right₀ (by decide) step.2)
  calc
    _ ≤ |2^(D-E)*z*v| + |u*t| := abs_sub _ _
    _ < 4*3^(h-2)*3^e + 3^(h-2)*(3^e*3) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(D-E))]
      have hz := (mul_le_mul_of_nonneg_right fp (abs_nonneg z)).trans_lt
        (mul_lt_mul_of_pos_left a.smallZ (by decide))
      exact add_lt_add (mul_lt_mul_of_nonneg_of_pos hz b.smallT.le (by positivity) (by positivity))
        (mul_lt_mul_of_nonneg_of_pos b.smallZ ht.le (abs_nonneg _) (by positivity))
    _ = 3^e*3^(h-2)*7 := by ring
    _ ≤ 3^e*3^(h-2)*3^2 := mul_le_mul_of_nonneg_left (by decide) (by positivity)
    _ = _ := by rw [← pow_add, ← pow_add, show e+(h-2)+2=e+h by omega]

/-- A nondecreasing chain of ends never moves behind its first end. -/
theorem first_le {e : ℕ → ℕ} {n : ℕ}
    (ends : ∀ i < n, e i ≤ e (i+1) ∧ e (i+1) ≤ e i + 2) : e 0 ≤ e n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (ih (fun i hi => ends i (by omega))).trans (ends n (by omega)).1

/-- Successive changes cancel all intermediate lift differences, including
when the end is repeated or jumps twice. -/
theorem propagate {H h : ℕ} {d e : ℕ → ℕ} {z t : ℕ → ℤ}
    (gap : 2 ≤ h) (n : ℕ)
    (step : ∀ i < n, d (i+1) ≤ d i ∧ d i ≤ d (i+1) + 1)
    (ends : ∀ i < n, e i ≤ e (i+1) ∧ e (i+1) ≤ e i + 2)
    (w : ∀ i ≤ n, Window (H+e i) (h-2) h (d i) (z i) (t i)) :
    2^(e n-e 0)*z 0*t n = z n*t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev : ∀ i < n, e i ≤ e (i+1) ∧ e (i+1) ≤ e i + 2 :=
      fun i hi => ends i (by omega)
    have eq := ih (fun i hi => step i (by omega)) prev (fun i hi => w i (by omega))
    have move := ends n (by omega)
    have last := CrossChain.adjacent gap (E := H+e n) (D := H+e (n+1))
      ⟨by omega,by omega⟩ (step n (by omega)) (w n (by omega)) (w (n+1) le_rfl)
    rw [Nat.add_sub_add_left] at last
    have split : e (n+1)-e 0 = (e (n+1)-e n)+(e n-e 0) := by
      have := first_le prev
      omega
    apply mul_right_cancel₀ ((w n (by omega)).nonzero (by omega))
    calc
      _ = 2^(e (n+1)-e n)*(2^(e n-e 0)*z 0*t n)*t (n+1) := by rw [split,pow_add]; ring
      _ = (2^(e (n+1)-e n)*z n*t (n+1))*t 0 := by rw [eq]; ring
      _ = _ := by rw [last]; ring

#print axioms adjacent
#print axioms first_le
#print axioms propagate

end CollatzConjecture.CrossChain

/-!
# Minimal initial deletion for a crossing class

The first member of a pair belongs to the class `U`. Its safe rival may
belong to the larger group `V`. Safety refers to the entire initial block
of length `e₀`, independently of the length deleted.
-/

namespace CollatzConjecture.CrossDelete

variable {ι : Type*} {U V : Finset ι} {w : ι → List Bool} {Safe : ι → Prop} {e₀ : ℕ}

/-- The first deletion that admits a safe rival is positive. Every shorter
deletion separates each class member from all its distinct safe rivals. -/
theorem exists_first_drop (hUV : U ⊆ V) (hne : U.Nonempty)
    (hw : (V : Set ι).InjOn w)
    (hrival : ∀ i ∈ U, ∃ j ∈ V, i ≠ j ∧ Safe j ∧ (w i).drop e₀ = (w j).drop e₀) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ e₀ ∧
      (∃ i ∈ U, ∃ j ∈ V, i ≠ j ∧ Safe j ∧ (w i).drop x = (w j).drop x) ∧
      ∀ y < x, ∀ i ∈ U, ∀ j ∈ V, i ≠ j → Safe j → (w i).drop y ≠ (w j).drop y := by
  classical
  let P := fun x : ℕ => ∃ i ∈ U, ∃ j ∈ V,
    i ≠ j ∧ Safe j ∧ (w i).drop x = (w j).drop x
  obtain ⟨i, hi⟩ := hne
  have he : P e₀ := ⟨i, hi, hrival i hi⟩
  have hex : ∃ x, P x := ⟨e₀, he⟩
  have hx : P (Nat.find hex) := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex he, hx, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at hx
    obtain ⟨a, ha, b, hb, hab, _, heq⟩ := hx
    exact hab (hw (hUV ha) hb (by simpa only [List.drop_zero] using heq))
  · intro y hy a ha b hb hab hs heq
    exact Nat.find_min hex hy ⟨a, ha, b, hb, hab, hs, heq⟩

/-- Deleting one fewer bit than the minimal rival pair requires is injective
on the whole crossing class. -/
theorem exists_drop_injOn (hUV : U ⊆ V) (hne : U.Nonempty)
    (hw : (V : Set ι).InjOn w) (hsafe : ∀ i ∈ U, Safe i)
    (hrival : ∀ i ∈ U, ∃ j ∈ V, i ≠ j ∧ Safe j ∧ (w i).drop e₀ = (w j).drop e₀) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ e₀ ∧
      (∃ i ∈ U, ∃ j ∈ V, i ≠ j ∧ Safe j ∧ (w i).drop x = (w j).drop x) ∧
      (U : Set ι).InjOn (fun i => (w i).drop (x - 1)) := by
  obtain ⟨x, hx, he, hpair, hmin⟩ := exists_first_drop hUV hne hw hrival
  refine ⟨x, hx, he, hpair, ?_⟩
  intro i hi j hj heq
  by_contra hij
  exact hmin (x - 1) (Nat.sub_lt hx Nat.one_pos) i hi j (hUV hj) hij (hsafe j hj) heq

end CollatzConjecture.CrossDelete

/-!
# Selecting a single slope for the whole crossing class

A window at index zero may extend beyond the minimal change by several
positions. Strip that common tail from its signed offset. The power of
two cancels simultaneously from the first congruence and the propagated
determinant. The other records need no window chains of their own once
a minimal pair and its chain are known.
-/

namespace CollatzConjecture.CrossSelect
open FitsWindowDeterminant FitsBinaryFamily CrossLog

theorem room {N M h e x : ℕ} (gap : 2 ≤ h) (short : x ≤ e)
    (safe : (2:ℤ)^e ≤ 3^(h-2)) (pad : (3:ℤ)^(M+h) < 2^(N+1)) :
    (2:ℤ)^x * 3^M ≤ 2^N := by
  have le : (2:ℤ)^x ≤ 3^(h-2) := (pow_le_pow_right₀ (by decide) short).trans safe
  have lim : (2:ℤ)*2^x*3^M < 2^(N+1) := by
    refine lt_of_le_of_lt ?_ pad
    rw [add_comm M, pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 3^2 * 3^(h-2) := mul_le_mul (by decide) le (by positivity) (by positivity)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le gap]
  rw [pow_succ] at lim
  linarith

/-- Arithmetic change data along the selected base through the last
changing start n. The trimmed signed difference is v. -/
def Chain (H M h a q x : ℕ) (v : ℤ) : Prop :=
  ∃ (n : ℕ) (d e : ℕ → ℕ) (z t : ℕ → ℤ),
    d 0 = M ∧ e 0 = q ∧ q ≤ n ∧ a ≤ n ∧ n ≤ e n ∧
    (∀ i < n, d (i+1) ≤ d i ∧ d i ≤ d (i+1)+1) ∧
    (∀ i < n, e i ≤ e (i+1) ∧ e (i+1) ≤ e i+2) ∧
    (∀ i ≤ n, Window (H+e i) (h-2) h (d i) (z i) (t i)) ∧
    z 0 = 2^(q-x)*v ∧ ¬ (2:ℤ)^(e n-n) ∣ z n

theorem endpoint {H M h a q x : ℕ} {v : ℤ} (gap : 2 ≤ h) (short : x ≤ q)
    (chain : Chain H M h a q x v) :
    ∃ (e L : ℕ) (t t' z' : ℤ), (3:ℤ)^(M+h) ∣ 2^(H+x)*t-v ∧
      t ≠ 0 ∧ v ≠ 0 ∧ x+L-1 ≤ e ∧ a+L ≤ e ∧
      2^(e-x)*v*t' = z'*t ∧ (¬ (2:ℤ)^L ∣ z') ∧ |t| < (3:ℤ)^M := by
  obtain ⟨n,d,e,z,t,dm,eq,qn,an,ne,step,ends,w,initial,last⟩ := chain
  have base := w 0 (by omega)
  rw [dm,eq,initial] at base
  refine ⟨e n,e n-n,t 0,t n,z n,?_,base.nonzero (by omega),?_,by omega,by omega,?_,last,
    base.smallT⟩
  · have c := base.congr
    rw [show H+q = (q-x)+(H+x) by omega, pow_add (2:ℤ), mul_assoc, ← mul_sub] at c
    exact Int.prime_three.pow_dvd_of_dvd_mul_left _
      (fun h => (by decide : ¬ (3 : ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)) c
  · intro zero
    exact base.changed (by rw [zero,mul_zero])
  · have det := CrossChain.propagate gap n step ends w
    rw [eq,initial,← mul_assoc,← pow_add,show e n-q+(q-x)=e n-x by omega] at det
    exact det

#print axioms endpoint
end CollatzConjecture.CrossSelect

/-!
# A power saving for one class of crossing records

Starting from an endpoint determinant, a certified drop of the initial
bits, and the padded gain bounds, the class size has a power saving.
The hypotheses on the determinant and initial deletion have to be
proved for a family before this theorem can be applied.
-/

namespace CollatzConjecture.WideRate
open FitsBinaryFamily CrossLog Finset

variable {C ε P ρ : ℝ}

private theorem convert_base (t : ℝ) : (2:ℝ)^t = 3^(alpha*t) := by
  have h : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<3)).ne'
  rw [Real.rpow_def_of_pos (by norm_num),Real.rpow_def_of_pos (by norm_num)]
  unfold alpha
  congr 1
  field_simp

private theorem reduce {M : ℕ} {D : ℝ}
    (pl : CrossPlan.Plan C ε P ρ) (size : D ≤ 25*(M:ℝ)*(2:ℝ)^(ε*(M:ℝ))) :
    D*(3:ℝ)^((lam*c P + beta*C*(c (1-P)-c P))*M +
      c P + 0.3057*(beta+ε*M)) ≤
      75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ)) := by
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
  rw [convert_base, mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ)<3)]
  rw [show 75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ))=
    25*(M:ℝ)*(3:ℝ)^((1:ℝ)+ρ*(M:ℝ)) by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<3), Real.rpow_one]
    ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [pl.constant,mul_le_mul_of_nonneg_right pl.rate (Nat.cast_nonneg M)]

variable {ι : Type*} {U : Finset ι} {H N a r x M : ℕ} {R : ℤ}
  {w digits : ι → List Bool} {u d : ι → ℤ}

theorem crossing {e L : ℕ} {t z t' z' : ℤ}
    (pl : CrossPlan.Plan C ε P ρ) (large : 1 ≤ M) (start : 1 ≤ x) (pos : 0 ≤ R)
    (congr : (3:ℤ)^r ∣ 2^(H+x)*t-z)
    (ht : t ≠ 0) (hz : z ≠ 0) (gap : x+L-1 ≤ e) (endPos : a+L ≤ e)
    (det : 2^(e-x)*z*t' = z'*t) (last : ¬ (2:ℤ)^L ∣ z')
    (lo : 2^x * (3:ℤ)^M ≤ 2^N) (hi : (2:ℤ)^N ≤ 3^r)
    (sm : |t| < (3:ℤ)^M) (sd : |z| ≤ R*2^x)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (d i) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (delete : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop (x-1)))
    (length : r ≤ N) (excess : (r:ℝ) ≤ C*(M:ℝ))
    (size : (R:ℝ) ≤ 3*(M:ℝ)*(2:ℝ)^(ε*(M:ℝ)))
    (cap : ∀ i ∈ U, ∀ j ≤ (w i).length,
      (3:ℝ)^((w i).take j).count true ≤
        2^(beta + ε*(M:ℝ)) * 2^(a+j)) :
    (U.card:ℝ) ≤ 75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ)) := by
  have he := pl.positive
  have hb : 0 ≤ beta := sub_nonneg.mpr
    (show 1 ≤ CrossNumerics.lam from (by norm_num : (1:ℝ) ≤ 1.584962).trans
      CrossNumerics.lam_bounds.1)
  obtain ⟨J,m,xJ,h,prod⟩ := CrossProduct.product pos congr ht hz gap endPos det last
    lo hi sm sd records width delete pl.bias pl.strict
    (by positivity : 0 ≤ beta + ε*(M:ℝ)) cap
  have estimate := CrossLog.bound pl.bias pl.strict
    (by positivity) prod (CrossScale.lengths start xJ h)
      (CrossScale.doubles hi length excess) pl.tail
  refine estimate.trans (reduce pl ?_)
  have q : 1 ≤ (M:ℝ)*(2:ℝ)^(ε*(M:ℝ)) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast large)
      (Real.one_le_rpow (by norm_num) (by positivity))
  have cast : (R.toNat:ℝ) = (R:ℝ) := by exact_mod_cast Int.toNat_of_nonneg pos
  rw [cast]
  linarith only [size,q]

#print axioms crossing
end CollatzConjecture.WideRate

/-!
# A uniform quadratic saving below the critical excess ratio

If δ is the distance from the critical ratio, use a bias of 0.04 δ
above one half and stop at gain exponent 0.003 δ².  The baseline
cost cancels exactly, keeping the estimate valid for arbitrarily small δ.
-/
namespace CollatzConjecture.CrossUniform
open CrossLog CrossPlan Real

private theorem lam_bounds : 1.584962 ≤ lam ∧ lam ≤ 1.584963 :=
  CrossNumerics.lam_bounds

private theorem beta_pos : 0 < beta := by
  unfold beta
  linarith only [lam_bounds.1]

theorem critical_le : critical ≤ 1.355 := by
  rw [critical, div_le_iff₀ (mul_pos (by norm_num) beta_pos)]
  unfold beta
  linarith only [lam_bounds.1]

private theorem log_lower {t : ℝ} (ht : -0.03 ≤ t) :
    t - 1.1*t^2 ≤ log (1+t) := by
  have hp : 0 < 1+t := by linarith
  have inv := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv, ← one_div] at inv
  have ub : 1/(1+t) ≤ 1-t+1.1*t^2 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 0.1+1.1*t by linarith)]
  linarith only [ub, inv]

private theorem gain {C δ x : ℝ} (lo : 1 < C) (hd : 0 ≤ δ) (hs : δ ≤ 0.355)
    (balance : lam - 2*beta*C = 2*beta*δ) (hx : x = 0.04*δ) :
    0.07*δ^2 ≤ (lam-beta*C)*log (1+2*x) + beta*C*log (1+(-(2*x))) := by
  have left : 0 ≤ lam-beta*C := by
    linarith only [lam_bounds.1, balance, mul_nonneg beta_pos.le hd]
  have right : 0 ≤ beta*C := mul_nonneg beta_pos.le (by linarith)
  have coeff : 0.07 ≤ 0.16*beta - 0.00704*lam := by
    unfold beta
    linarith only [lam_bounds.1]
  calc
    _ ≤ (0.16*beta - 0.00704*lam)*δ^2 := mul_le_mul_of_nonneg_right coeff (sq_nonneg _)
    _ = (lam-beta*C)*(2*x-1.1*(2*x)^2) + beta*C*(-(2*x)-1.1*(-(2*x))^2) := by
      rw [hx]
      linarith only [congrArg (fun y : ℝ => y * δ) balance]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (log_lower (by linarith)) left)
      (mul_le_mul_of_nonneg_left (log_lower (by linarith)) right)

private theorem log3pos : 0 < log 3 := log_pos (by norm_num)

private theorem rescale {P : ℝ} (hp : 0 < P) :
    c P * log 3 = log 2 - log (2*P) := by
  rw [c, div_mul_cancel₀ _ log3pos.ne', log_mul (by norm_num) hp.ne']
  ring

private theorem middle_rate {C δ x P : ℝ} (lo : 1 < C)
    (hd : 0 ≤ δ) (hs : δ ≤ 0.355) (hδ : δ = critical-C)
    (hx : x = 0.04*δ) (hP : P = 0.5+x) :
    lam*c P + beta*C*(c (1-P)-c P) ≤ 1 - 0.01*δ^2 := by
  have balance : lam - 2*beta*C = 2*beta*δ := by
    rw [hδ, mul_sub, critical, mul_div_cancel₀ _ (mul_pos (by norm_num) beta_pos).ne']
  have baseline : lam * log 2 = log 3 :=
    div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have pos : 0 < P := by linarith
  have comp : 0 < 1-P := by linarith
  apply (mul_le_mul_iff_left₀ log3pos).mp
  rw [add_mul, mul_assoc lam, mul_assoc (beta*C), sub_mul, rescale pos, rescale comp,
    show 2*P = 1+2*x by linarith, show 2*(1-P) = 1+(-(2*x)) by linarith]
  linarith only [gain lo hd hs balance hx, baseline, sq_nonneg δ,
    mul_le_mul_of_nonneg_right log_three_lt_d9.le (sq_nonneg δ)]

private theorem cost_antitone {p q : ℝ} (hp : 0 < p) (pq : p ≤ q) : c q ≤ c p :=
  div_le_div_of_nonneg_right (neg_le_neg (log_le_log hp pq)) log3pos.le

/-- One choice of exponent for the whole open range of admissible ratios. -/
theorem uniform {C : ℝ} (lo : 1 < C) (hi : C < CrossPlan.critical) :
    ∃ ε P, CrossPlan.Plan C ε P (1 - (CrossPlan.critical-C)^2/400) := by
  let δ := critical-C
  let x := 0.04*δ
  let P := 0.5+x
  have hd : 0 ≤ δ := sub_nonneg.mpr hi.le
  have hs : δ ≤ 0.355 := by dsimp [δ]; linarith only [lo, critical_le]
  have hp : 1/2 ≤ P := by dsimp [P, x]; linarith only [hd]
  have hq : P ≤ 0.5165 := by dsimp [P, x]; linarith only [hs]
  have ha : alpha ≤ 0.631 := by
    rw [alpha, div_le_iff₀ log3pos]
    linarith only [log_two_lt_d9, log_three_gt_d9]
  refine ⟨0.003*δ^2, P, lo, hi.le.trans critical_le, by positivity, ?_, ?_, hp,
    by linarith only [hq], ?_, ?_, ?_⟩
  · have sq := mul_le_mul hs hs hd (by norm_num)
    change 0.999 ≤ 1 - δ^2/400
    linarith only [sq]
  · change 1 - 0.9*(0.003*δ^2) ≤ 1 - δ^2/400
    linarith only [sq_nonneg δ]
  · have bound : 0.601374 ≤ c 0.5165 := CrossNumerics.odd_bounds.1
    exact (by norm_num : (0.5994:ℝ) ≤ 0.601374).trans
      (bound.trans (cost_antitone (by linarith only [hp]) hq))
  · have half : c (1/2) = alpha := by
      rw [c, one_div, log_inv, neg_neg, alpha]
    have ub := cost_antitone (by norm_num) hp
    rw [half] at ub
    unfold beta
    linarith only [ub, ha, lam_bounds.2]
  · have main := middle_rate (P := P) (x := x) lo hd hs rfl rfl rfl
    change _ ≤ 1 - δ^2/400
    linarith only [main, mul_le_mul_of_nonneg_right ha (sq_nonneg δ), sq_nonneg δ]

#print axioms uniform
end CollatzConjecture.CrossUniform

/-!
# A certified row of the crossing estimate at excess ratio 1.35

The odd and double costs have nonnegative total coefficients after
collecting terms. This permits two short integer power comparisons to
supply both upper bounds without subtracting rounded logarithms.
-/

namespace CollatzConjecture.CrossRow

open Real CrossLog

private theorem odd_bounds : 0.5994 ≤ c 0.50175 ∧ c 0.50175 ≤ 0.62774958 := by
  have hn : (4000:ℕ)^591 ≤ 2007^591 * 3^371 := by decide +kernel
  have hr : (4000:ℝ)^591 ≤ 2007^591 * 3^371 := by exact_mod_cast hn
  have hi := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hi
  norm_num at hi
  have hp : 0 < log 3 := log_pos (by norm_num)
  constructor
  · refine CrossNumerics.rate.1.trans ?_
    exact div_le_div_of_nonneg_right
      (neg_le_neg (log_le_log (by norm_num : (0:ℝ) < 0.50175) (by norm_num : (0.50175:ℝ) ≤ 0.5165))) hp.le
  · rw [c, show (0.50175:ℝ) = 2007/4000 by norm_num, log_div (by norm_num) (by norm_num),
      div_le_iff₀ hp]
    linarith only [hi, hp]

private theorem double_bound : c (1 - 0.50175) ≤ 0.63412128 := by
  have hn : (4000:ℕ)^973 ≤ 1993^973 * 3^617 := by decide +kernel
  have hr : (4000:ℝ)^973 ≤ 1993^973 * 3^617 := by exact_mod_cast hn
  have hi := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hi
  norm_num at hi
  have hp : 0 < log 3 := log_pos (by norm_num)
  rw [c, show (1 - 0.50175:ℝ) = 1993/4000 by norm_num, log_div (by norm_num) (by norm_num),
    div_le_iff₀ hp]
  linarith only [hi, hp]

theorem row : CrossPlan.Plan 1.35 0.0000047 0.50175 0.999996 := by
  have hl : 1.584962 ≤ lam ∧ lam ≤ 1.584963 := CrossNumerics.lam_bounds
  have hb : 0 ≤ beta := by unfold beta; linarith only [hl.1]
  have hu : beta ≤ 0.584963 := by unfold beta; linarith only [hl.2]
  have ha : alpha ≤ 0.631 := by
    have h := CrossNumerics.alpha_bound
    rw [CrossNumerics.alpha, one_div, CrossNumerics.lam, inv_div] at h
    exact h
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, odd_bounds.1, ?_, ?_⟩
  · linarith only [odd_bounds.2, hu]
  · have left : 0 ≤ lam - beta * 1.35 := by linarith only [hl.1, hu]
    have right : 0 ≤ beta * 1.35 := by positivity
    linarith only [mul_le_mul_of_nonneg_left odd_bounds.2 left,
      mul_le_mul_of_nonneg_left double_bound right, hl.2, hu, ha]

#print axioms row

end CollatzConjecture.CrossRow

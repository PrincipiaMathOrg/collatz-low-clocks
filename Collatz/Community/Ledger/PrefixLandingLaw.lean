import Collatz.Community.Ledger.ApartLandingSquare
import Collatz.Community.Ledger.MovingLandingLaw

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
# First entries on complete prefix classes and on selected pairs

Following PairMergeRate and the comparison in ProgressionErasure,
use the late-event estimate of MovingLandingLaw. No deadline.

* prefix_law. Let X=2^k. Condition on any union of complete residue classes
  modulo 2^s in [X,2X), even one class. Test the arm 3^p x+c with 0<=c<3^p.
  For L(s+p)<=k with absolute L, the rate of any event stable above
  H<=2^(k/2) is within o(1) of its own global natural density. The error
  is relative to the number of rows in the union, uniformly in all choices.
* prefix_entries. For the entire first-entry table at or below r<2^(k/2),
  the normalized L1 discrepancy tends uniformly to zero. The table
  includes the symbol 0 for no entry.
* apart_domination. Take any subset of the octave on which first entries
  of x and 3x+2 strictly below K<=2^(k/2) exist and differ. The count of
  a late event of natural density d on one arm (p<=1) is at most
  C X/sqrt(k) (d+o(1)), with absolute C.

Only an upper bound is asserted for arbitrary further selection.
The proof gives no joint law on two arms with distinct entries and
makes no assumption on survival, permanent disagreement or Collatz.
-/

namespace CollatzConjecture.Ceiling.PrefixLandingLaw
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding ProgressionErasure ApartLandingSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

def facetStable (H : ℕ) (F : ℕ → Prop) := ∀ x ≥ H, F (T x) ↔ F x
def facetMean (F : ℕ → Prop) (d : ℝ) :=
  Tendsto (positiveStartsFraction F) atTop (𝓝 d)

lemma facet_mean (hf : facetStable H F) : ∃ d : ℝ, facetMean F d :=
  has_late_mean (r:=H) (fun x hx => hf x hx.le)

/-- One onset works for all late-invariant tests simultaneously. -/
theorem facet_event (he : 0 < ε) :
    ∃ L : ℕ, ∀ H N : ℕ, L*(H+1) ≤ N →
      ∀ F d, facetStable H F → facetMean F d →
        |positiveStartsFraction F N - d| < ε := by
  by_contra! h
  choose R M hM P v hs hd q using h
  have t : Wide R M := fun a => (eventually_ge_atTop a).mono fun i b =>
    (Nat.mul_le_mul_right (R i+1) b).trans (hM i)
  have he' := late_event (A:=P) (v:=v) t (fun i x hx => hs i x hx.le) hd
  have hl := he'.abs
  rw [abs_zero] at hl
  exact he.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hl q)

noncomputable def facetOct (N : ℕ) (F : ℕ → Prop) :=
  ∑ x ∈ Ico N (2*N), flag (F x)

lemma facet_cut (hN : 0 < N) (F : ℕ → Prop) :
    facetOct N F = total (2*N-1) F - total (N-1) F := by
  have hu : Icc 1 (2*N-1) = Icc 1 (N-1) ∪ Ico N (2*N) := by
    ext x; simp only [mem_union,mem_Icc,mem_Ico]; omega
  have hd : Disjoint (Icc 1 (N-1)) (Ico N (2*N)) := by
    rw [disjoint_left]
    intro x h g
    simp only [mem_Icc,mem_Ico] at h g
    omega
  rw [facetOct,total,total,hu,sum_union hd,add_sub_cancel_left]

lemma facet_total (hN : 0 < N) (h : |positiveStartsFraction F N - d| < ε) :
    |total N F - (N:ℝ)*d| < (N:ℝ)*ε := by
  have hv : (0:ℝ) < N := by exact_mod_cast hN
  rw [← total_norm] at h
  have hh := mul_lt_mul_of_pos_left h hv
  rw [← show |(N:ℝ)|=N from abs_of_pos hv,← abs_mul,mul_sub] at hh
  simp only [abs_of_pos hv,mul_div_cancel₀ _ hv.ne'] at hh
  exact hh

end CollatzConjecture.Ceiling.PrefixLandingLaw

namespace CollatzConjecture.Ceiling.PrefixLandingLaw
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding ProgressionErasure ApartLandingSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

theorem facet_oct (he : 0 < ε) :
    ∃ L : ℕ, ∀ H N : ℕ, L*(H+1) ≤ N →
      ∀ F d, facetStable H F → facetMean F d →
        |facetOct N F - (N:ℝ)*d| < (N:ℝ)*ε := by
  obtain ⟨L,h⟩ := facet_event (show 0 < ε/3 by positivity)
  refine ⟨L+2,?_⟩
  intro H N hN F d hf hd
  rw [add_mul] at hN
  have hn : 1 < N := by omega
  have ha := facet_total (by omega : 0 < N-1) (h H _ (by omega) F d hf hd)
  have hb := facet_total (by omega : 0 < 2*N-1) (h H _ (by omega) F d hf hd)
  rw [Nat.cast_sub (by omega),Nat.cast_one,abs_lt] at ha
  rw [Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,abs_lt] at hb
  rw [facet_cut (by omega),abs_lt]
  constructor <;> linarith

lemma facet_project (h : |facetOct (3^p*V) F - (↑(3^p*V:ℕ):ℝ)*d| < (↑(3^p*V:ℕ):ℝ)*ε) :
    |facetOct (3^p*V) F / 3^p - (V:ℝ)*d| < (V:ℝ)*ε := by
  push_cast at h
  rw [abs_lt] at h ⊢
  have hp : (0:ℝ) < 3^p := by positivity
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hp]
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hp]
    linarith

end CollatzConjecture.Ceiling.PrefixLandingLaw

namespace CollatzConjecture.Ceiling.PrefixLandingLaw
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding ProgressionErasure ApartLandingSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

lemma facet_shift (hf : facetStable H F) (hx : 2^t*H ≤ x) :
    F (T^[t] x) ↔ F x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',hf _ (ferry_before hx (Nat.le_succ t))]
    exact ih ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ t))).trans hx)

/-- A single original low word. b ranges over [V,2V). -/
noncomputable def facetWord (V s p c u : ℕ) (F : ℕ → Prop) :=
  ∑ b ∈ Ico V (2*V), flag (F (ferrySource s p c u b))

noncomputable def facetProbe (F : ℕ → Prop) (_j x : ℕ) := flag (F x)

lemma facet_probe (F : ℕ → Prop) (j x : ℕ) : |facetProbe F j x| ≤ 1 :=
  (abs_of_nonneg (flag_bounds (F x)).1).trans_le (flag_bounds _).2

lemma facet_source_le (hb : 2^t*U ≤ b) (hu : H ≤ U) (s p c u : ℕ) :
    2^(t+s)*H ≤ ferrySource s p c u b := by
  rw [add_comm t s,pow_add,mul_assoc]
  have h := (Nat.mul_le_mul_left (2^t) hu).trans hb
  refine (Nat.mul_le_mul_left (2^s) h).trans ?_
  unfold ferrySource
  exact (Nat.le_add_left _ u).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
    (Nat.le_add_right ..))

lemma facet_test_word (hf : facetStable H F) (hu : H ≤ U) (t s p c u : ℕ) :
    facetWord (2^t*U) s p c u F =
    trackSum t (ferryDepth s p c u) (ferryStart s p c u) U U (facetProbe F) := by
  rw [facetWord,trackSum,show 2^t*(U+U) = 2*(2^t*U) by ring]
  refine sum_congr rfl fun b hb => ?_
  have h := facet_shift hf (facet_source_le (mem_Ico.mp hb).1 hu s p c u)
  rw [Function.iterate_add_apply,ferry_enter] at h
  exact congrArg flag (propext h.symm)

lemma facet_test_full (hf : facetStable H F) (hu : H ≤ U) (t p : ℕ) :
    trackFull t p U U (facetProbe F) = facetOct (3^p*(2^t*U)) F := by
  rw [trackFull,show 3^p*(2^t*(U+U)) = 2*(3^p*(2^t*U)) by ring]
  refine sum_congr rfl fun x hx => ?_
  exact congrArg flag (propext (facet_shift hf ((ferry_height p t hu).trans (mem_Ico.mp hx).1)))

end CollatzConjecture.Ceiling.PrefixLandingLaw

namespace CollatzConjecture.Ceiling.PrefixLandingLaw
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding ProgressionErasure ApartLandingSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

/-- Uniform replacement within *each* prescribed low word. -/
theorem facet_transfer (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ t U s p c u H : ℕ, 0 < t → 0 < U → B*(s+p) ≤ t → c < 3^p → u < 2^s → H ≤ U →
      ∀ F, facetStable H F →
        |facetWord (2^t*U) s p c u F -
          facetOct (3^ferryDepth s p c u*(2^t*U)) F / 3^ferryDepth s p c u| ≤
          (↑(2^t*U:ℕ):ℝ)*ferryError C A t U := by
  obtain ⟨B,C,hB,hC,h⟩ := track_erase A
  refine ⟨B,C,hB,hC,?_⟩
  intro t U s p c u H ht hU hl hc hu hh F hf
  rw [facet_test_word hf hh,← facet_test_full hf hh]
  refine (h t _ _ U U 3 ht ((Nat.mul_le_mul_left B (ferry_depth s p c u)).trans hl)
    hU (by decide) (ferry_start hu hc) _ (facet_probe F)).trans ?_
  unfold ferryError
  push_cast
  have he : (0:ℝ) < U := by exact_mod_cast hU
  refine le_of_eq ?_
  rw [mul_add ((2:ℝ)^t*U),mul_assoc ((2:ℝ)^t) _ (20/(U:ℝ)),mul_div_cancel₀ _ he.ne']
  ring

lemma facet_error (C : ℝ) (he : 0 < ε) :
    ∃ q : ℕ, ∀ t U : ℕ, 0 < t → q ≤ t → t ≤ U → ferryError C 1 t U ≤ ε := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((C+20)/ε)
  rw [div_lt_iff₀ he] at hq
  refine ⟨q,?_⟩
  intro t U ht hqt htu
  have hh : (0:ℝ) < t := by exact_mod_cast ht
  have ht' : (t:ℝ) ≤ U := by exact_mod_cast htu
  have hq' : (q:ℝ) ≤ t := by exact_mod_cast hqt
  rw [ferryError,pow_one]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 20)
    hh ht')).trans ?_
  rw [← add_div,div_le_iff₀ hh,mul_comm ε]
  exact hq.le.trans (mul_le_mul_of_nonneg_right hq' he.le)

end CollatzConjecture.Ceiling.PrefixLandingLaw

namespace CollatzConjecture.Ceiling.PrefixLandingLaw
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding ProgressionErasure ApartLandingSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

lemma facet_room (ht : 2*L ≤ t) (hU : 0 < U) (hu : H ≤ U) (p : ℕ) :
    L*(H+1) ≤ 3^p*(2^t*U) := by
  calc
    _ ≤ L*(2*U) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*L*U := by ring
    _ ≤ 2^t*U := Nat.mul_le_mul_right _ (ht.trans Nat.lt_two_pow_self.le)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

/-- Uniform over all tests, labels, heights and prescribed words.
The length of the initial word can grow linearly in the number of bits.
The proportion allowed is absolute and independent of the tolerance. -/
theorem prefix_uniform :
    ∃ B : ℕ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∃ q : ℕ,
    ∀ t U s p c u H : ℕ, q ≤ t → t ≤ U → B*(s+p) ≤ t → c < 3^p → u < 2^s → H ≤ U →
      ∀ F d, facetStable H F → facetMean F d →
        |facetWord (2^t*U) s p c u F - (↑(2^t*U:ℕ):ℝ)*d| < (↑(2^t*U:ℕ):ℝ)*ε := by
  obtain ⟨B,C,hB,_,h⟩ := facet_transfer 1
  refine ⟨B,hB,?_⟩
  intro ε he
  obtain ⟨q,hq⟩ := facet_error C (half_pos he)
  obtain ⟨L,hL⟩ := facet_oct (half_pos he)
  refine ⟨1+q+2*L,?_⟩
  intro t U s p c u H ht hU hl hc hu hh F d hf hd
  have ht' : 0 < t := by omega
  have hu' := ht'.trans_le hU
  have h1 := (h t U s p c u H ht' hu' hl hc hu hh F hf).trans
    (mul_le_mul_of_nonneg_left (hq t U ht' (by omega) hU) (by positivity))
  have h2 := facet_project (hL H _ (facet_room (t:=t) (L:=L) (by omega) hu' hh
    (ferryDepth s p c u)) F d hf hd)
  refine (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt h1 h2).trans_le ?_)
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.PrefixLandingLaw

namespace CollatzConjecture.Ceiling.PrefixLandingLaw
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding ProgressionErasure ApartLandingSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

def facetRows (X s : ℕ) (G : Finset ℕ) :=
  (Ico X (2*X)).filter (fun x => x%2^s ∈ G)

noncomputable def facetCount (S : Finset ℕ) (p c : ℕ) (F : ℕ → Prop) :=
  ∑ x ∈ S, flag (F (ferryArm p c x))

lemma facet_split (V : ℕ) (hG : G ⊆ range (2^s)) (g : ℕ → ℝ) :
    (∑ x ∈ facetRows (2^s*V) s G, g x) =
      ∑ u ∈ G, ∑ b ∈ Ico V (2*V), g (u+2^s*b) := by
  rw [facetRows,sum_filter,show 2*(2^s*V)=2^s*(V+V) by ring,track_range]
  have h : (range (2^s)).filter (fun u => u ∈ G) = G :=
    Finset.ext fun x => ⟨fun hx => (mem_filter.mp hx).2,
      fun hx => mem_filter.mpr ⟨hG hx,hx⟩⟩
  conv => rhs; rw [← h,sum_filter]
  refine sum_congr rfl fun u hu => ?_
  rw [show 2*V=V+V by omega,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hu)]
  by_cases e : u ∈ G
  · simp [e,add_comm V]
  · simp [e]

lemma facet_card (V : ℕ) (hG : G ⊆ range (2^s)) :
    (facetRows (2^s*V) s G).card = G.card*V := by
  have he := facet_split V hG (fun _ => 1)
  have ht : 2*V-V=V := by omega
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico,ht] at he
  exact_mod_cast he

lemma facet_words (V p c : ℕ) (F : ℕ → Prop) (hG : G ⊆ range (2^s)) :
    facetCount (facetRows (2^s*V) s G) p c F = ∑ u ∈ G, facetWord V s p c u F :=
  facet_split V hG (fun x => flag (F (ferryArm p c x)))

lemma facet_selected (h : S ⊆ Ico (ferryBase s t U) (2*ferryBase s t U))
    (ha : ∀ x ∈ S, ferryApart K x) (hk : K ≤ 2^t*U) :
    S ⊆ facetRows (ferryBase s t U) s (ferryGate s) := by
  intro x hx
  have he := (Nat.mul_le_mul_left (2^s) hk).trans (mem_Ico.mp (h hx)).1
  exact mem_filter.mpr ⟨h hx,ferry_no_meeting (ferry_apart (ha x hx) he)⟩

end CollatzConjecture.Ceiling.PrefixLandingLaw

namespace CollatzConjecture.Ceiling.PrefixLandingLaw
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding ProgressionErasure ApartLandingSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

lemma facet_clock (hB : 0 < L) (hp : 4*L*(s+p) ≤ k) (hk : 4*q+4 ≤ k) :
    ∃ t v : ℕ, s+(t+v) = k ∧ q ≤ t ∧ t ≤ 2^v ∧ L*(s+p) ≤ t ∧ k/2 ≤ v := by
  let t := k/4
  have ht : L*(s+p) ≤ t := by unfold t; rw [mul_assoc] at hp; omega
  have hs : s+p ≤ t := (Nat.le_mul_of_pos_left _ hB).trans ht
  have h4 : 4*t ≤ k := by unfold t; omega
  refine ⟨t,k-(s+t),by omega,by unfold t; omega,?_,ht,by omega⟩
  exact (show t ≤ k-(s+t) by omega).trans Nat.lt_two_pow_self.le

lemma facet_combine (V p c : ℕ) (hG : G ⊆ range (2^s))
    (h : ∀ u < 2^s, |facetWord V s p c u F - (V:ℝ)*d| < (V:ℝ)*ε) :
    |facetCount (facetRows (2^s*V) s G) p c F - (facetRows (2^s*V) s G).card*d| ≤
      ((facetRows (2^s*V) s G).card:ℝ)*ε := by
  rw [facet_words V p c F hG,facet_card V hG,Nat.cast_mul,mul_assoc,mul_assoc,
    ← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun u hu => (h u (mem_range.mp (hG hu))).le)).trans ?_)
  rw [sum_const,nsmul_eq_mul]

/-- Every nonempty union of low words, including one word, has the
same asymptotic law on everything invariant above the cutoff. -/
theorem prefix_law :
    ∃ L : ℕ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ,
    ∀ k s p c H : ℕ, k₀ ≤ k → L*(s+p) ≤ k → c < 3^p → H ≤ 2^(k/2) →
    ∀ G, G ⊆ range (2^s) → ∀ F d, facetStable H F → facetMean F d →
      |facetCount (facetRows (2^k) s G) p c F - (facetRows (2^k) s G).card*d| ≤
        ((facetRows (2^k) s G).card:ℝ)*ε := by
  obtain ⟨B,hB,h⟩ := prefix_uniform
  refine ⟨4*B,by positivity,?_⟩
  intro ε he
  obtain ⟨q,hq⟩ := h ε he
  refine ⟨4*q+4,?_⟩
  intro k s p c H hk hp hc hh G hG F d hf hd
  obtain ⟨t,v,he,ht,hv,hl,hr⟩ := facet_clock hB hp hk
  rw [← he,pow_add,pow_add]
  exact facet_combine _ _ _ hG (fun u hu =>
    hq t _ s p c u H ht hv hl hc hu (hh.trans (Nat.pow_le_pow_right (by decide) hr)) F d hf hd)

end CollatzConjecture.Ceiling.PrefixLandingLaw

namespace CollatzConjecture.Ceiling.PrefixLandingLaw
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding ProgressionErasure ApartLandingSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

noncomputable def facetCell (S : Finset ℕ) (p c r a : ℕ) :=
  facetCount S p c (fun x => entry r x = a)

lemma facet_entry_test (r : ℕ) (A : Finset ℕ) :
    facetStable (r+1) (fun x => entry r x ∈ A) := by
  intro x hx
  simp only [entry_above (show r < x from hx)]

lemma facet_entry_sum (S : Finset ℕ) (p c r : ℕ) (A : Finset ℕ) :
    facetCount S p c (fun x => entry r x ∈ A) =
      ∑ a ∈ A, facetCell S p c r a := by
  rw [facetCount,sum_congr rfl (fun x _ => entry_flags r _ A),sum_comm]
  rfl

/-- Uniform first-entry comparison with the full natural law, including
the symbol 0 for no entry. The union of classes may be chosen adaptively. -/
theorem prefix_entries {π : ℕ → ℕ → ℝ} (hπ : EntryLaw π) :
    ∃ L : ℕ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ,
    ∀ k s p c r : ℕ, k₀ ≤ k → L*(s+p) ≤ k → c < 3^p → r < 2^(k/2) →
    ∀ G, G ⊆ range (2^s) →
      let S := facetRows (2^k) s G
      ∑ a ∈ range (r+1), |facetCell S p c r a - S.card*π r a| ≤ (S.card:ℝ)*ε := by
  obtain ⟨L,hL,h⟩ := prefix_law
  refine ⟨L,hL,?_⟩
  intro ε he
  obtain ⟨q,hq⟩ := h (ε/2) (half_pos he)
  refine ⟨q,?_⟩
  intro k s p c r hk hp hc hr G hG S
  have b (A : Finset ℕ) :
      |∑ a ∈ A, (facetCell S p c r a - S.card*π r a)| ≤ (S.card:ℝ)*(ε/2) := by
    have hu : facetMean (fun x => entry r x ∈ A) (∑ z ∈ A, π r z) :=
      (tendsto_finsetSum (f:=fun z n => entryCell r n z) A fun z _ => hπ _ z).congr
        fun _ => (entry_totals ..).symm
    rw [sum_sub_distrib,← facet_entry_sum,← mul_sum]
    exact hq k s p c (r+1) hk hp hc hr G hG _ _ (facet_entry_test r A) hu
  obtain ⟨U,V,_,_,e⟩ := two_regions (fun a => facetCell S p c r a - S.card*π r a) (range (r+1))
  rw [e]
  have h1 := (abs_le.mp (b U)).2
  have h2 := (abs_le.mp (b V)).1
  linarith only [h1,h2]

end CollatzConjecture.Ceiling.PrefixLandingLaw

namespace CollatzConjecture.Ceiling.PrefixLandingLaw
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding ProgressionErasure ApartLandingSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

lemma facet_gate_bound (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1024+8*L ≤ k →
    ∃ s : ℕ, L*(s+1) ≤ k ∧
      Real.sqrt k * (facetRows (2^k) s (ferryGate s)).card ≤ C*2^k ∧
      ∀ K : ℕ, K ≤ 2^(k/2) → ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart K x) →
        S ⊆ facetRows (2^k) s (ferryGate s) := by
  obtain ⟨J,hJ,h⟩ := ferry_gate_rate
  refine ⟨Real.sqrt (16*(L:ℝ))*J,by positivity,?_⟩
  intro k hk
  obtain ⟨s,t,v,hk',_,htk,_,_,hst,hls,hv,_⟩ := ferry_clocks hL hk
  have he : 2^k = ferryBase s t (2^v) := by rw [← hk',pow_add,pow_add]; rfl
  refine ⟨s,hst.trans htk,?_,?_⟩
  · have hl : (k:ℝ) ≤ 16*L*((s:ℝ)+1) := by exact_mod_cast hls
    have hr := Real.sqrt_le_sqrt hl
    rw [Real.sqrt_mul (by positivity)] at hr
    rw [he,ferryBase,facet_card _ (ferry_gate_sub s),Nat.cast_mul]
    rw [show (2:ℝ)^k=2^s*(↑(2^t*2^v:ℕ):ℝ) by rw [← hk',pow_add,pow_add]; norm_cast]
    refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h s)
      (Nat.cast_nonneg (2^t*2^v))) (Real.sqrt_nonneg (16*(L:ℝ)))
    exact le_trans (le_of_eq (by ring)) (h1.trans_eq (by ring))
  · intro K hK S hs ha
    rw [he] at hs ⊢
    have hh := hK.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hv)
    exact facet_selected hs ha (hh.trans (Nat.le_mul_of_pos_left _ (by positivity)))

lemma facet_monotone (h : S ⊆ G) (p c : ℕ) (F : ℕ → Prop) :
    facetCount S p c F ≤ facetCount G p c F :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (flag_bounds _).1)

end CollatzConjecture.Ceiling.PrefixLandingLaw

namespace CollatzConjecture.Ceiling.PrefixLandingLaw
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding ProgressionErasure ApartLandingSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

lemma facetMean.nn (p : facetMean F d) : 0 ≤ d := by
  refine ge_of_tendsto p (Eventually.of_forall fun n => ?_)
  rw [← total_norm]
  exact div_nonneg (sum_nonneg (fun _ _ => (flag_bounds _).1)) (Nat.cast_nonneg _)

/-- The selected sample has an upper bound by an absolute multiple
of the full limiting probability, uniformly over all late-invariant
events on one arm. No deadline is imposed in this statement. -/
theorem apart_domination :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ,
    ∀ k H K p c : ℕ, k₀ ≤ k → H ≤ 2^(k/2) → K ≤ 2^(k/2) → p ≤ 1 → c < 3^p →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart K x) →
    ∀ F d, facetStable H F → facetMean F d →
      Real.sqrt k * facetCount S p c F ≤ C*2^k*(d+ε) := by
  obtain ⟨L,hL,h⟩ := prefix_law
  obtain ⟨C,hC,g⟩ := facet_gate_bound hL
  refine ⟨C,hC,?_⟩
  intro ε he
  obtain ⟨q,hq⟩ := h ε he
  refine ⟨max q (1024+8*L),?_⟩
  intro k H K p c hk hH hK hp hc S hs ha F d hf hd
  obtain ⟨h1,h2⟩ := max_le_iff.mp hk
  obtain ⟨s,hsk,hb,hg⟩ := g k h2
  have ha' := hg K hK S hs ha
  have hu := hq k s p c H h1 ((Nat.mul_le_mul_left L (Nat.add_le_add_left hp s)).trans hsk)
    hc hH _ (ferry_gate_sub s) F d hf hd
  have hx := (facet_monotone ha' p c F).trans (sub_le_iff_le_add.mp (abs_le.mp hu).2)
  rw [← mul_add,add_comm ε d] at hx
  refine (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg k)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (add_nonneg hd.nn he.le)

end CollatzConjecture.Ceiling.PrefixLandingLaw

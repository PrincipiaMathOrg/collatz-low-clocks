import Mathlib
import Collatz.Community.Ledger.JointFactorCosts
import Collatz.Community.Ledger.PadePrimeCancellation
import Collatz.Community.Ledger.PadeNumericRates

/-!
MID04: complete uniform high-tier prime-product saving and actual364-rate
consumer. Existing source277, prime geometry/cancellation, rate and
logarithm authors retain their respective mathematics and proof credits.
Only the three explicit PublishedThetaInputs remain analytic hypotheses.
This proves no complete Growth theorem or global Collatz obligation.
-/

/-!
Uniform analytic transport for the existing paper277 prime cells.
This is a formalization of the cited Chebyshev argument, not a new estimate.
The three outside analytic results are explicit hypotheses, never axioms.
Natural logarithms are used throughout; base-two conversion divides by log2.
-/
namespace CollatzConjecture.PadeThetaSaving

def upperError : ℚ := 193378 / 10^13

def lowerLoss (strong : Bool) : ℚ :=
  if strong then 91639 / 10^9 else 1303 / 10^6

def lowerCutoff (strong : Bool) : ℕ :=
  if strong then 486000000 else 1155901

/-- Exactly the three published inputs consumed by the frozen182 rows.
The non-strict versions below follow from the cited strict bounds.
Broadbent--Kadiri--Lumley--Ng--Wilk(2021), Corollary2.1 gives the
global upper bound. Schoenfeld(1976), Theorem6*,(5.2*) gives the
0.998697 lower bound for x>=1155901, unconditionally. BKLNW Table14,
ThetaEpsilon row logX0=20, gives the last bound for x>exp20.
None of these published results is asserted to be formalized here. -/
structure PublishedThetaInputs : Prop where
  broadbent2021_upper : ∀ x : ℝ, 0 ≤ x →
    Chebyshev.theta x ≤ (1 + (upperError : ℝ))*x
  schoenfeld1976_lower : ∀ x : ℝ, 1155901 ≤ x →
    (1 - (1303/10^6 : ℝ))*x ≤ Chebyshev.theta x
  broadbent2021_table14_lower : ∀ x : ℝ, Real.exp 20 < x →
    (1 - (91639/10^9 : ℝ))*x ≤ Chebyshev.theta x

theorem exp_twenty_lt_cutoff : Real.exp 20 < (486000000 : ℝ) := by
  have he := Real.exp_one_lt_d9
  have hp : Real.exp 20 = (Real.exp 1)^20 := by
    simp
  rw [hp]
  calc
    (Real.exp 1)^20 < (2.7182818286 : ℝ)^20 := by
      exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
    _ < 486000000 := by norm_num

theorem PublishedThetaInputs.lower (h : PublishedThetaInputs) (strong : Bool)
    (x : ℝ) (hx : (lowerCutoff strong : ℝ) ≤ x) :
    (1 - (lowerLoss strong : ℝ))*x ≤ Chebyshev.theta x := by
  cases strong
  · simpa [lowerLoss] using
      h.schoenfeld1976_lower x (by simpa [lowerCutoff] using hx)
  · simpa [lowerLoss] using h.broadbent2021_table14_lower x
      (exp_twenty_lt_cutoff.trans_le (by simpa [lowerCutoff] using hx))

def gap (L U : ℚ) (strong : Bool) : ℚ :=
  max 0 ((1-lowerLoss strong)*U-(1+upperError)*L)

/-- A range check at the smallest scale proves the required range at every
larger scale. Crossing a later threshold cannot invalidate the chosen bound. -/
theorem lower_range_all_scales {U : ℚ} (hU : 0 ≤ U)
    {nstar N : ℕ} (hN : nstar ≤ N) (strong : Bool)
    (hrange : (lowerCutoff strong : ℚ) ≤ U*nstar) :
    (lowerCutoff strong : ℝ) ≤ (U : ℝ)*N := by
  have h0 : (lowerCutoff strong : ℝ) ≤ (U : ℝ)*(nstar : ℝ) := by
    exact_mod_cast hrange
  have hNr : (nstar : ℝ) ≤ N := by exact_mod_cast hN
  have hUr : (0 : ℝ) ≤ U := by exact_mod_cast hU
  exact h0.trans (mul_le_mul_of_nonneg_left hNr hUr)

/-- The clipped rational cell saving holds uniformly. The zero branch is
justified by theta monotonicity, rather than dropping negative cells. -/
theorem cell_theta_saving (h : PublishedThetaInputs) {L U : ℚ}
    (hL : 0 ≤ L) (hLU : L ≤ U) (strong : Bool)
    {nstar N : ℕ} (hN : nstar ≤ N)
    (hrange : (lowerCutoff strong : ℚ) ≤ U*nstar) :
    (N : ℝ)*(gap L U strong : ℝ) ≤
      Chebyshev.theta ((U : ℝ)*N)-Chebyshev.theta ((L : ℝ)*N) := by
  have hUr : (0 : ℝ) ≤ U := by exact_mod_cast hL.trans hLU
  have hLr : (0 : ℝ) ≤ L := by exact_mod_cast hL
  have hLUr : (L : ℝ) ≤ U := by exact_mod_cast hLU
  have hlo := h.lower strong ((U : ℝ)*N)
    (lower_range_all_scales (hL.trans hLU) hN strong hrange)
  have hhi := h.broadbent2021_upper ((L : ℝ)*N)
    (mul_nonneg hLr (Nat.cast_nonneg N))
  have hmono := Chebyshev.theta_mono
    (mul_le_mul_of_nonneg_right hLUr (Nat.cast_nonneg N))
  have hgap : (gap L U strong : ℝ) =
      max 0 ((1-(lowerLoss strong : ℝ))*(U : ℝ)-(1+(upperError : ℝ))*(L : ℝ)) := by
    simp only [gap, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_one, Rat.cast_add]
  rw [hgap]
  by_cases hdiff : (1-(lowerLoss strong : ℝ))*(U : ℝ)-
      (1+(upperError : ℝ))*(L : ℝ) ≤ 0
  · rw [max_eq_left hdiff, mul_zero]
    exact sub_nonneg.mpr hmono
  · rw [max_eq_right (le_of_not_ge hdiff)]
    calc
      (N : ℝ)*((1-(lowerLoss strong : ℝ))*(U : ℝ)-(1+(upperError : ℝ))*(L : ℝ)) =
          (1-(lowerLoss strong : ℝ))*((U : ℝ)*N)-
            (1+(upperError : ℝ))*((L : ℝ)*N) := by ring
      _ ≤ _ := sub_le_sub hlo hhi

#print axioms exp_twenty_lt_cutoff
#print axioms lower_range_all_scales
#print axioms cell_theta_saving
end CollatzConjecture.PadeThetaSaving


/-!
# Exact theta/log transport for the actual Padé prime product

The intervals are genuinely half-open: lo < p <= hi. Ordered disjoint
cells are counted once. The last identity uses the SAME primeSet/divisor
as the existing PadePrimeGeometry module; no saving estimate is assumed.
Chebyshev.theta and Real.log use natural logarithms. Base-two conversion
is stated separately and divides by Real.log 2.

This reuses the existing JointFactorGcd.log_nat_product theorem. It proves
an exact finite identity, not an explicit prime-distribution bound, numeric
row saving, Growth estimate or global cycle exclusion.
-/

namespace CollatzConjecture.PadeThetaProduct
open Finset
open scoped BigOperators
set_option maxHeartbeats 2000000

/-- Exactly the primes in the half-open real interval (lo,hi]. -/
noncomputable def intervalPrimes (lo hi : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊hi⌋₊ \ Nat.primesLE ⌊lo⌋₊

theorem mem_intervalPrimes {lo hi : ℝ} {p : ℕ} :
    p ∈ intervalPrimes lo hi ↔ p.Prime ∧ lo < (p : ℝ) ∧ (p : ℝ) ≤ hi := by
  simp only [intervalPrimes, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hhi, hp⟩, hlo⟩
    have hlt : ⌊lo⌋₊ < p := by
      by_contra! hh
      exact hlo ⟨hh,hp⟩
    exact ⟨hp, (Nat.floor_lt' hp.ne_zero).mp hlt,
      (Nat.le_floor_iff' hp.ne_zero).mp hhi⟩
  · rintro ⟨hp,hlo,hhi⟩
    refine ⟨⟨(Nat.le_floor_iff' hp.ne_zero).mpr hhi,hp⟩, ?_⟩
    intro hh
    exact (not_lt_of_ge ((Nat.le_floor_iff' hp.ne_zero).mp hh.1)) hlo

theorem sum_log_intervalPrimes {lo hi : ℝ} (hlohi : lo ≤ hi) :
    (∑ p ∈ intervalPrimes lo hi, Real.log (p : ℝ)) =
      Chebyshev.theta hi - Chebyshev.theta lo := by
  unfold intervalPrimes
  apply (eq_sub_iff_add_eq).mpr
  rw [Chebyshev.theta_eq_sum_primesLE hi,
    Chebyshev.theta_eq_sum_primesLE lo]
  exact Finset.sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hlohi))

theorem log_product_intervalPrimes {lo hi : ℝ} (hlohi : lo ≤ hi) :
    Real.log ((∏ p ∈ intervalPrimes lo hi, p : ℕ) : ℝ) =
      Chebyshev.theta hi - Chebyshev.theta lo := by
  rw [JointFactorGcd.log_nat_product (intervalPrimes lo hi) (fun p => p)
    (fun p hp => (mem_intervalPrimes.mp hp).1.pos)]
  exact sum_log_intervalPrimes hlohi

/-- Internal union: duplicates cannot be silently multiplied into a divisor. -/
noncomputable def primeUnion {α : Type*} (lo hi : α → ℝ) : List α → Finset ℕ
  | [] => ∅
  | c::cs => intervalPrimes (lo c) (hi c) ∪ primeUnion lo hi cs

theorem mem_primeUnion {α : Type*} (lo hi : α → ℝ) (cells : List α) (p : ℕ) :
    p ∈ primeUnion lo hi cells ↔
      ∃ c ∈ cells, p ∈ intervalPrimes (lo c) (hi c) := by
  induction cells with
  | nil => simp [primeUnion]
  | cons c cs ih => simp [primeUnion,ih]

theorem mem_primeUnion_iff {α : Type*} (lo hi : α → ℝ) (cells : List α) (p : ℕ) :
    p ∈ primeUnion lo hi cells ↔
      p.Prime ∧ ∃ c ∈ cells, lo c < (p : ℝ) ∧ (p : ℝ) ≤ hi c := by
  rw [mem_primeUnion]
  simp only [mem_intervalPrimes]
  aesop

/-- Genuine ordered disjointness prevents repeated prime contributions.
No positivity or separation beyond hi(c)<=lo(d) is silently presumed. -/
theorem sum_log_primeUnion {α : Type*} (lo hi : α → ℝ) (cells : List α)
    (hvalid : ∀ c ∈ cells, lo c ≤ hi c)
    (hordered : cells.Pairwise (fun c d => hi c ≤ lo d)) :
    (∑ p ∈ primeUnion lo hi cells, Real.log (p : ℝ)) =
      (cells.map fun c => Chebyshev.theta (hi c) - Chebyshev.theta (lo c)).sum := by
  revert hvalid hordered
  induction cells with
  | nil => intro _ _; simp [primeUnion]
  | cons c cs ih =>
      intro hvalid hordered
      obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hordered
      have hd : Disjoint (intervalPrimes (lo c) (hi c)) (primeUnion lo hi cs) := by
        apply Finset.disjoint_left.mpr
        intro p hp hu
        obtain ⟨d,hd,hpd⟩ := (mem_primeUnion lo hi cs p).mp hu
        have hphead := (mem_intervalPrimes.mp hp).2.2
        have hptail := (mem_intervalPrimes.mp hpd).2.1
        have hsep := hhead d hd
        linarith
      simp only [primeUnion, List.map_cons, List.sum_cons]
      rw [Finset.sum_union hd,
        sum_log_intervalPrimes (hvalid c (by simp)),
        ih (fun d hd => hvalid d (by simp [hd])) htail]

/-- Exact transport from ANY proved membership characterization of the
actual finite prime set. There is no assumed logarithmic saving. -/
theorem log_product_eq_sum_theta_of_membership {α : Type*}
    (lo hi : α → ℝ) (cells : List α) (S : Finset ℕ)
    (hvalid : ∀ c ∈ cells, lo c ≤ hi c)
    (hordered : cells.Pairwise (fun c d => hi c ≤ lo d))
    (hmem : ∀ p, p ∈ S ↔
      p.Prime ∧ ∃ c ∈ cells, lo c < (p : ℝ) ∧ (p : ℝ) ≤ hi c) :
    Real.log ((∏ p ∈ S, p : ℕ) : ℝ) =
      (cells.map fun c => Chebyshev.theta (hi c) - Chebyshev.theta (lo c)).sum := by
  have hS : S = primeUnion lo hi cells := by
    ext p
    rw [mem_primeUnion_iff]
    exact hmem p
  rw [hS, JointFactorGcd.log_nat_product (primeUnion lo hi cells) (fun p => p)
    (fun p hp => ((mem_primeUnion_iff lo hi cells p).mp hp).1.pos)]
  exact sum_log_primeUnion lo hi cells hvalid hordered

private theorem sum_map_div {α : Type*} (cells : List α) (f : α → ℝ) (d : ℝ) :
    (cells.map f).sum / d = (cells.map fun c => f c / d).sum := by
  induction cells with
  | nil => simp
  | cons c cs ih => simp [add_div,ih]

theorem logb_two_product_eq_sum_theta_of_membership {α : Type*}
    (lo hi : α → ℝ) (cells : List α) (S : Finset ℕ)
    (hvalid : ∀ c ∈ cells, lo c ≤ hi c)
    (hordered : cells.Pairwise (fun c d => hi c ≤ lo d))
    (hmem : ∀ p, p ∈ S ↔
      p.Prime ∧ ∃ c ∈ cells, lo c < (p : ℝ) ∧ (p : ℝ) ≤ hi c) :
    Real.logb 2 ((∏ p ∈ S, p : ℕ) : ℝ) =
      (cells.map fun c =>
        (Chebyshev.theta (hi c) - Chebyshev.theta (lo c)) / Real.log 2).sum := by
  rw [Real.logb, log_product_eq_sum_theta_of_membership lo hi cells S hvalid hordered hmem]
  exact sum_map_div cells _ _

/-- The exact SAME actual divisor as PadePrimeGeometry, all natural scales.
checkRow supplies membership completeness and ordered disjointness. No
theta lower bound, saving, cancellation estimate, or large-N hypothesis. -/
theorem log_divisor_eq_sum_theta {r : PadePrimeGeometry.Row}
    (hr : PadePrimeGeometry.checkRow r = true) (N : ℕ) :
    Real.log (PadePrimeGeometry.divisor r N : ℝ) =
      (r.cells.map fun c =>
        Chebyshev.theta ((PadePrimeGeometry.upperQ r c : ℝ) * (N : ℝ)) -
        Chebyshev.theta ((PadePrimeGeometry.lowerQ r c : ℝ) * (N : ℝ))).sum := by
  have hc : PadePrimeGeometry.checkCells r 0 r.cells = true := by
    have hh := hr
    simp only [PadePrimeGeometry.checkRow, Bool.and_eq_true] at hh
    exact hh.2
  let lo : PadePrimeGeometry.Cell → ℝ := fun c => (PadePrimeGeometry.lowerQ r c : ℝ) * N
  let hi : PadePrimeGeometry.Cell → ℝ := fun c => (PadePrimeGeometry.upperQ r c : ℝ) * N
  have hvalid : ∀ c ∈ r.cells, lo c ≤ hi c := by
    intro c hcm
    have hq := (PadePrimeGeometry.checkCells_sound hc hcm).2.1.le
    have hR : (PadePrimeGeometry.lowerQ r c : ℝ) ≤ PadePrimeGeometry.upperQ r c := by
      exact_mod_cast hq
    exact mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg N)
  have hordered : r.cells.Pairwise (fun c d => hi c ≤ lo d) := by
    apply List.Pairwise.imp ?_ (PadePrimeGeometry.checkCells_disjoint hc)
    intro c d hcd
    have hR : (PadePrimeGeometry.upperQ r c : ℝ) ≤ PadePrimeGeometry.lowerQ r d := by
      exact_mod_cast hcd
    exact mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg N)
  have hmem : ∀ p, p ∈ PadePrimeGeometry.primeSet r N ↔
      p.Prime ∧ ∃ c ∈ r.cells, lo c < (p : ℝ) ∧ (p : ℝ) ≤ hi c := by
    intro p
    rw [PadePrimeGeometry.mem_primeSet_iff hr]
    dsimp [lo,hi]
    norm_cast
  exact log_product_eq_sum_theta_of_membership lo hi r.cells
    (PadePrimeGeometry.primeSet r N) hvalid hordered hmem

theorem logb_two_divisor_eq_sum_theta {r : PadePrimeGeometry.Row}
    (hr : PadePrimeGeometry.checkRow r = true) (N : ℕ) :
    Real.logb 2 (PadePrimeGeometry.divisor r N : ℝ) =
      (r.cells.map fun c =>
        (Chebyshev.theta ((PadePrimeGeometry.upperQ r c : ℝ) * (N : ℝ)) -
        Chebyshev.theta ((PadePrimeGeometry.lowerQ r c : ℝ) * (N : ℝ))) /
          Real.log 2).sum := by
  rw [Real.logb, log_divisor_eq_sum_theta hr N]
  exact sum_map_div r.cells _ _

#print axioms log_product_intervalPrimes
#print axioms log_product_eq_sum_theta_of_membership
#print axioms log_divisor_eq_sum_theta
#print axioms logb_two_divisor_eq_sum_theta
end CollatzConjecture.PadeThetaProduct


/-!
Natural-log saving of the SAME complete prime divisor already constructed
by PadePrimeGeometry. The original cell geometry/cancellation proofs and
source277 numerical discovery retain their authors' credits. Only the
three named published theta estimates remain outside analytic inputs.
-/
namespace CollatzConjecture.PadePrimeSaving
open PadePrimeGeometry PadeThetaSaving

def selectedStrong (r : Row) (c : Cell) : Bool :=
  decide ((486000000 : ℚ) ≤ upperQ r c*nstar)

def cellSavingQ (r : Row) (c : Cell) : ℚ :=
  gap (lowerQ r c) (upperQ r c) (selectedStrong r c)

def savingQ (r : Row) : ℚ := (r.cells.map (cellSavingQ r)).sum

def checkSavingRanges (r : Row) : Bool :=
  r.cells.all fun c => decide
    ((lowerCutoff (selectedStrong r c) : ℚ) ≤ upperQ r c*nstar)

theorem checked_cell_range {r : Row} (hr : checkSavingRanges r = true)
    {c : Cell} (hc : c ∈ r.cells) :
    (lowerCutoff (selectedStrong r c) : ℚ) ≤ upperQ r c*nstar := by
  exact of_decide_eq_true (List.all_eq_true.mp hr c hc)

theorem cell_bound (h : PublishedThetaInputs) {r : Row}
    (hr : checkRow r = true) (hrange : checkSavingRanges r = true)
    {c : Cell} (hc : c ∈ r.cells) {N : ℕ} (hN : nstar ≤ N) :
    (N : ℝ)*(cellSavingQ r c : ℝ) ≤
      Chebyshev.theta ((upperQ r c : ℝ)*N)-
        Chebyshev.theta ((lowerQ r c : ℝ)*N) := by
  have hrow := hr
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hrow
  have hg := checkCells_sound hrow.2 hc
  exact cell_theta_saving h hg.1 hg.2.1.le (selectedStrong r c) hN
    (checked_cell_range hrange hc)

/-- Summing does not lose negative/zero cells; the rational certificate
retains the original clipping. Disjointness is used separately when the
theta sum is identified with the log of the actual prime divisor. -/
theorem sum_theta_saving (h : PublishedThetaInputs) {r : Row}
    (hr : checkRow r = true) (hrange : checkSavingRanges r = true)
    {N : ℕ} (hN : nstar ≤ N) :
    (N : ℝ)*(savingQ r : ℝ) ≤
      (r.cells.map fun c => Chebyshev.theta ((upperQ r c : ℝ)*N)-
        Chebyshev.theta ((lowerQ r c : ℝ)*N)).sum := by
  calc
    (N : ℝ)*(savingQ r : ℝ) =
        (r.cells.map fun c => (N : ℝ)*(cellSavingQ r c : ℝ)).sum := by
      rw [List.sum_map_mul_left]
      congr 1
      simp only [savingQ, Rat.cast_list_sum, List.map_map, Function.comp_def]
    _ ≤ _ := List.sum_le_sum (fun c hc => cell_bound h hr hrange hc hN)

#print axioms cell_bound
#print axioms sum_theta_saving
end CollatzConjecture.PadePrimeSaving


/-!
Scalar saving data ONLY for the existing author's104prime geometries.
No copied geometry/type/primeSet/divisor definition is introduced.
Every geometry/triple/order and all364literal numeric SourceRate.saving
fields were independently matched against the original source certificate.
Original m22_cert.json SHA256:
d68b99f9314368dcb436b3e4ccea97efa836996bc0ce5e51c578923d5938117f.
Underlying source277/numeric/geometry authors retain their credits.
-/
namespace CollatzConjecture.PadePrimeSavingCertificate

def expectedSaving : List ℚ := [
  (2441387964994805365965978384693687971/7486383126002550000000000000000000000), -- geometry0
  (5260124450283369192585725068237441/22481546566050000000000000000000000), -- geometry1
  (3054531199920668407276689187963/11532931410000000000000000000000), -- geometry2
  (6564935936319185347634486398507501/20864760666750000000000000000000000), -- geometry3
  (519603922632620583936630705426259/2139662274750000000000000000000000), -- geometry4
  (40205265003919289120599312967751713/200989913593218750000000000000000000), -- geometry5
  (5269313054060621143517905430527827187/23931880484762250000000000000000000000), -- geometry6
  (6564935914512649780614071065145027/20864760666750000000000000000000000), -- geometry7
  (76363279474741997232935681313101/288323285250000000000000000000000), -- geometry8
  (2634656560893961959166895351351804081/11965940242381125000000000000000000000), -- geometry9
  (16082105891951011656904867734686921/80395965437287500000000000000000000), -- geometry10
  (51900378916236244162085189825241/254136132250000000000000000000000), -- geometry11
  (17685091968963111676959817836870797/105506139771532500000000000000000000), -- geometry12
  (61368118274243411219430884417999989/262284709937250000000000000000000000), -- geometry13
  (18175349812601060944892411585590997/101635346777250000000000000000000000), -- geometry14
  (69786383687223356885369943225088111/368044673621625000000000000000000000), -- geometry15
  (5646423389573110915307838792152636167/37760889967081531250000000000000000000), -- geometry16
  (583701170432869758659230024739516743/3679700195296125000000000000000000000), -- geometry17
  (1627311959502789109336836975503/10973337375000000000000000000000), -- geometry18
  (52268217097467001338439316676653/395843072625000000000000000000000), -- geometry19
  (271674223213396471768414058792923/1311982922250000000000000000000000), -- geometry20
  (1703600223202847221557394280336749301/14382984687113109375000000000000000000), -- geometry21
  (271674225110184739478125512804857/1311982922250000000000000000000000), -- geometry22
  (64315579814713563591141451142209781/393427064905875000000000000000000000), -- geometry23
  (49181739801930269167571937763/423432625000000000000000000000), -- geometry24
  (378731750189459735152869675272622683/1267488383511350000000000000000000000), -- geometry25
  (18310410001537201334852610331306608497/56147873445019125000000000000000000000), -- geometry26
  (25980196594109287942393434297263/106983113737500000000000000000000), -- geometry27
  (276162517331797158017902358277366619/2198477690805825000000000000000000000), -- geometry28
  (71560667109102501798267379904053/465115610334375000000000000000000), -- geometry29
  (1607308953071428305143235348284173/6810026050953125000000000000000000), -- geometry30
  (77150829028613200865322939810900743/326881250445750000000000000000000000), -- geometry31
  (240289101417770945597720809148792233/1231020879338250000000000000000000000), -- geometry32
  (471103180656774376974091063725923/2938755828937500000000000000000000), -- geometry33
  (507086811091844775033683103716437597/1792668649161390000000000000000000000), -- geometry34
  (10763982591425615266330518963451/39841086312500000000000000000000), -- geometry35
  (2130366118706405514645480801862394503/7129622157251343750000000000000000000), -- geometry36
  (62091661836641391158020192487746801/263077859693250000000000000000000000), -- geometry37
  (17629361589734436871526880670680550733/67455771235602750000000000000000000000), -- geometry38
  (1845869585514695536465128466281514369/7486383126002550000000000000000000000), -- geometry39
  (27688044061197917200138655914438711267/112295746890038250000000000000000000000), -- geometry40
  (639725552596545685573123384991001007/3147368897499750000000000000000000000), -- geometry41
  (2244905801924362836750685218879619/12943566099556640625000000000000000), -- geometry42
  (7183146356263249280111972423579569187/27936553031367750000000000000000000000), -- geometry43
  (17629361804221973806718642208309771283/67455771235602750000000000000000000000), -- geometry44
  (683008285475225176739326735293206743/2893856456625750000000000000000000000), -- geometry45
  (2754152471809117467875703871019269/14116372959150000000000000000000000), -- geometry46
  (7986120836436271782364193362290116521/31745173995566281250000000000000000000), -- geometry47
  (146781581478427635851841871061/543287540625000000000000000000), -- geometry48
  (71837299220142887308852657450808728313/253961391964530250000000000000000000000), -- geometry49
  (4938355235558765707101553501983869/24162496276939453125000000000000000), -- geometry50
  (22634356688854651159709044704489551423/91554907895855250000000000000000000000), -- geometry51
  (147219196953751840004641512994812631/654052289234093750000000000000000000), -- geometry52
  (3591573208163466243933364433442901783/13968276515683875000000000000000000000), -- geometry53
  (220828794710794169558827033306401599/981078433851140625000000000000000000), -- geometry54
  (63888966526396171447913046076740611129/253961391964530250000000000000000000000), -- geometry55
  (5612089112473205510206196405130989/22187004220631250000000000000000000), -- geometry56
  (1707006613346446648667014393971226987/8797420721717306250000000000000000000), -- geometry57
  (3160337975943880949008665656530327645277/14068680846680084625000000000000000000000), -- geometry58
  (3342802759301126054683355836070861/13682712218175000000000000000000000), -- geometry59
  (135806142080807847862148414179293727/549329447375131500000000000000000000), -- geometry60
  (7824781346496392826170489887435555967/33612537171776062500000000000000000000), -- geometry61
  (47592914163071626474679514493768589/162153296239429687500000000000000000), -- geometry62
  (224483565653210610523714428135630253/887480168825250000000000000000000000), -- geometry63
  (573781773323699712894943868149801/2940911033156250000000000000000000), -- geometry64
  (3038911565665663095889963704562357/12438829289250000000000000000000000), -- geometry65
  (6320675904731905937839349775286874001781/28137361693360169250000000000000000000000), -- geometry66
  (323778050005601311775919061658519034450527/1331386352421788412750000000000000000000000), -- geometry67
  (23127003892260267283596092859248409861581/95099025172984886625000000000000000000000), -- geometry68
  (16735015020319369622941545633175695426398093/89633208701167580266228125000000000000000000), -- geometry69
  (27026445598030405344503983521222095902867/113373282781916807650000000000000000000000), -- geometry70
  (20269834333421603803355874104516095050161/85029962086437605737500000000000000000000), -- geometry71
  (354873169413560852182456379515217207/1801773307960762500000000000000000000), -- geometry72
  (27228504423009997488715080226621964401/133499564472524250000000000000000000000), -- geometry73
  (605922583873257136567140116000903/2825195485750000000000000000000000), -- geometry74
  (694818117989847134564583019915305670609/2768912024376873375000000000000000000000), -- geometry75
  (77775572877872239290279969668213971/305423642492718750000000000000000000), -- geometry76
  (1337472438881967651525584060913282391/6060465537497043750000000000000000000), -- geometry77
  (4429754664332985216951513750629772139/20009940415664574375000000000000000000), -- geometry78
  (118024664044944165137538846264724701947/515777067062160750000000000000000000000), -- geometry79
  (124437693649731250324632931062273329/585351050481697500000000000000000000), -- geometry80
  (8305819246278802058119954620468109/39695030448328125000000000000000000), -- geometry81
  (276528207164181160092602143819402039/1300780112181550000000000000000000000), -- geometry82
  (885950943038911430656242099255168734711/4001988083132914875000000000000000000000), -- geometry83
  (118024662617343026344358104515962256751/515777067062160750000000000000000000000), -- geometry84
  (53498897097370580168172014857646951647/242418621499881750000000000000000000000), -- geometry85
  (17796653166979032271302469961343119689121556727/78713181192257325795831750000000000000000000000), -- geometry86
  (46512588686463066722738674998375887/222292170510637500000000000000000000), -- geometry87
  (8662044530966649367594748801093043021803/45866099271886111968750000000000000000000), -- geometry88
  (17796653063529530609126317200245350558104858487/78713181192257325795831750000000000000000000000), -- geometry89
  (66513168072447436318318692987571263647/295620087782928562500000000000000000000), -- geometry90
  (538214561819406552300069863395216926683/2848520786535708375000000000000000000000), -- geometry91
  (8481829912062146228435325298818683/47429828496050000000000000000000000), -- geometry92
  (310724370798626783392011140980579903553459/1481025053699441625375000000000000000000000), -- geometry93
  (1359282492934548354174099708668997817/6415050665109586500000000000000000000), -- geometry94
  (132638190269787014953041826201172219/791296048286493750000000000000000000), -- geometry95
  (11677585119781698064220260002679/57180629756250000000000000000000), -- geometry96
  (473984214109274479605427776636683557/2515063901600250000000000000000000000), -- geometry97
  (81556701106631288917641581704443757429/407879696671697250000000000000000000000), -- geometry98
  (477961847416351731983419753045360488517/2463277802080845750000000000000000000000), -- geometry99
  (23699211029107785153037143951684779/125753195080012500000000000000000000), -- geometry100
  (11793901243801447994779088416699/78583254750000000000000000000000), -- geometry101
  (182061691333862867713599524976743/1327238537625000000000000000000000), -- geometry102
  (72978548991904890117619671153282257/543726816805046875000000000000000000) -- geometry103
]

/-- The182source rows in their original92+90order. -/
def rowGeometry : List ℕ := [
  0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,
  26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,
  52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,
  78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,1,2,20,31,25,0,39,3,52,38,43,
  47,51,34,56,67,71,84,70,89,86,93,94,90,95,5,87,96,26,83,80,85,97,48,6,60,68,
  72,4,35,66,64,69,63,62,74,36,53,44,54,98,73,7,55,49,65,99,76,11,100,27,75,9,
  8,40,12,14,13,10,30,22,32,41,45,33,61,101,29,15,16,23,102,17,28,24,103,18,21,19
 ]

/-- Both numerator/denominator entries of each original row use this same
natural-log saving. This is only a data expansion, not a bound on D. -/
def expectedRateSavings : List ℚ :=
  rowGeometry.flatMap fun i => [expectedSaving.getD i 0,expectedSaving.getD i 0]

end CollatzConjecture.PadePrimeSavingCertificate


/-!
Kernel certificate for the original182high-tier uniform prime savings.
The exact original104geometries, cells, prime set and integer divisor are
reused from their existing author's PadePrimeGeometry namespace. The scalar
saving data was independently aligned against all364literal SourceRate
fields and the original JSON. Source277 and the numerical/geometry/logarithm
authors retain their respective mathematics and proof credits. These finite
proofs only discharge the givens of the parent's uniform analytic transport.
-/
namespace CollatzConjecture.PadePrimeSavingCertificate

open PadePrimeGeometry PadePrimeSaving
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The selected published lower estimate applies already at nstar,
therefore the generic transport applies at EVERY larger scale. -/
theorem all_geometry_ranges : geometries.all checkSavingRanges = true := by
  decide +kernel

/-- Exact natural-log savings, including the original clipping, match the
independently restored scalar fields for all104existing geometries. -/
theorem all_geometry_savings : geometries.map savingQ = expectedSaving := by
  decide +kernel

/-- The182source rows use the geometry author's original92+90index map. -/
theorem source_geometry_map :
    rowGeometry = placeTwoIndices ++ placeThreeIndices := by
  decide +kernel

theorem certificate_counts :
    expectedSaving.length = 104 ∧ rowGeometry.length = 182 ∧
      expectedRateSavings.length = 364 := by
  decide +kernel

theorem frozen_geometry_range {r : Row} (hr : r ∈ geometries) :
    checkSavingRanges r = true := by
  exact List.all_eq_true.mp all_geometry_ranges r hr

#print axioms all_geometry_ranges
#print axioms all_geometry_savings
#print axioms source_geometry_map
#print axioms certificate_counts
#print axioms frozen_geometry_range

end CollatzConjecture.PadePrimeSavingCertificate


/-!
The364existing actual coefficient-size rates use the SAME104geometries and
natural-log saving now supplied by the parent's uniform prime-product proof.
This consumes the original numerical author's unchanged public aggregate
rate list, not its removed presentation-specific aliases. Original source277,
geometry, analytic-rate and logarithm authors retain all respective credits.
-/
namespace CollatzConjecture.PadePrimeSavingRateMatch

open PadePrimeGeometry PadePrimeSaving PadeSourceRates
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def compatible (r : SourceRate) (g : Row) : Bool :=
  decide (r.a = g.a) && decide (r.b = g.b) &&
    decide (r.nstar = nstar) && decide (r.saving = savingQ g)

/-- All actual numerator/denominator rate records have a matching existing
geometry, including both fractions, the threshold and exact natural saving. -/
theorem all_rate_geometries :
    PadeHighFrozenRates.rates.all
      (fun r => geometries.any (fun g => compatible r g)) = true := by
  decide +kernel

/-- This is the direct input to the unconditional-divisor size consumer:
the only analytic assumptions are in the parent's prime-product theorem. -/
theorem rate_has_geometry {r : SourceRate} (hr : r ∈ PadeHighFrozenRates.rates) :
    ∃ g ∈ geometries, r.a = g.a ∧ r.b = g.b ∧ r.nstar = nstar ∧
      r.saving = savingQ g := by
  obtain ⟨g,hg,hcomp⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp all_rate_geometries r hr)
  refine ⟨g,hg,?_⟩
  simpa only [compatible,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hcomp

#print axioms all_rate_geometries
#print axioms rate_has_geometry

end CollatzConjecture.PadePrimeSavingRateMatch


/-!
The high-tier rate saving is derived for the SAME actual all-prime divisor,
at EVERY scale N>=625000000. No assumed divisor-size/saving premise remains.
The only external analytic hypotheses are the three precisely named
published Chebyshev inequalities in PublishedThetaInputs. The original
prime-cell/cancellation, numeric364, log-product and source277 work retains
its authors' credit. This is not a complete Growth or Collatz theorem.
-/
namespace CollatzConjecture.PadePrimeSaving
open PadePrimeGeometry PadeThetaSaving PadePrimeSavingCertificate

theorem frozen_log_saving (h : PublishedThetaInputs) {r : Row}
    (hr : r ∈ geometries) {N : ℕ} (hN : nstar ≤ N) :
    (N : ℝ)*(savingQ r : ℝ) ≤ Real.log (divisor r N : ℝ) := by
  have hrow : checkRow r = true := List.all_eq_true.mp all_geometry_valid r hr
  rw [PadeThetaProduct.log_divisor_eq_sum_theta hrow N]
  exact sum_theta_saving h hrow (frozen_geometry_range hr) hN

/-- Unit-explicit base-two form of the same proved saving. The rational
saving stored by the numeric consumer is a NATURAL-log coefficient. -/
theorem frozen_log2_saving (h : PublishedThetaInputs) {r : Row}
    (hr : r ∈ geometries) {N : ℕ} (hN : nstar ≤ N) :
    (N : ℝ)*((savingQ r : ℝ)/Real.log 2) ≤
      Real.log (divisor r N : ℝ)/Real.log 2 := by
  have hb := div_le_div_of_nonneg_right (frozen_log_saving h hr hN)
    (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  simpa only [mul_div_assoc] using hb

/-- Common divisibility and quantitative size belong to one identical
complete prime product, uniformly in z and in the unbounded scale. -/
theorem frozen_cancellation_and_saving (h : PublishedThetaInputs) {r : Row}
    (hr : r ∈ geometries) {N : ℕ} (hN : nstar ≤ N) (z : ℤ) :
    CancellationAt r N z ∧
      (N : ℝ)*(savingQ r : ℝ) ≤ Real.log (divisor r N : ℝ) := by
  exact ⟨frozen_row_cancellation hr hN z, frozen_log_saving h hr hN⟩

end CollatzConjecture.PadePrimeSaving

namespace CollatzConjecture.PadePrimeSavingRates
open PadePrimeGeometry PadeThetaSaving PadePrimeSavingCertificate
open PadeSourceRates PadeRateSizes
open PadePrimeSavingRateMatch

/-- Every one of the364 actual size rates now has its genuine common
prime divisor and its logarithmic saving proved from the published inputs.
The selected size uses either adjacent Padé degree, as in the original API. -/
theorem normalized_size_with_actual_divisor (h : PublishedThetaInputs)
    {r : SourceRate} (hr : r ∈ PadeHighFrozenRates.rates)
    {N p' : ℕ} (hN : (r.nstar : ℝ) ≤ N)
    (hp' : p' = floorP r N ∨ p' = floorP r N+1) :
    ∃ g ∈ geometries, r.a = g.a ∧ r.b = g.b ∧
      (∀ z : ℤ, CancellationAt g N z) ∧
      (N : ℝ)*(r.saving : ℝ) ≤ Real.log (divisor g N : ℝ) ∧
      selectedSize r N p'/(divisor g N : ℝ) ≤
        Real.exp ((N : ℝ)*(r.rate : ℝ)*Real.log 2) := by
  obtain ⟨g,hg,ha,hb,hn,hs⟩ := rate_has_geometry hr
  have hNN : nstar ≤ N := by
    have hh : (nstar : ℝ) ≤ N := by simpa only [hn] using hN
    exact_mod_cast hh
  have hc : ∀ z : ℤ, CancellationAt g N z :=
    fun z => frozen_row_cancellation hg hNN z
  have hlog : (N : ℝ)*(r.saving : ℝ) ≤ Real.log (divisor g N : ℝ) := by
    simpa only [hs] using PadePrimeSaving.frozen_log_saving h hg hNN
  have hpD : 0 < (divisor g N : ℝ) := by
    have hh : 0 < divisor g N := (hc 0).1
    exact_mod_cast hh
  exact ⟨g,hg,ha,hb,hc,hlog,
    PadeHighFrozenRates.all_normalized_size_bounds hr hN hp' hpD hlog⟩

#print axioms PadePrimeSaving.frozen_log_saving
#print axioms PadePrimeSaving.frozen_log2_saving
#print axioms PadePrimeSaving.frozen_cancellation_and_saving
#print axioms normalized_size_with_actual_divisor
end CollatzConjecture.PadePrimeSavingRates

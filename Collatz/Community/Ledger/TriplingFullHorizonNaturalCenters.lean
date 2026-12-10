import Collatz.Community.Ledger.SparseExponentialFamily
import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.LastExit
import Collatz.Ledger.BoundedOrbitDensity
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
import Collatz.Community.Ledger.TriplingFullHorizonOddSaturation
import Collatz.Community.Ledger.TriplingFullHorizonProgression
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! Natural centers of the original full-horizon sparse support, the link
to an escaping ordinary orbit, the additive-log bound for outside prices,
and simultaneous original helper tariffs. See Principia n-2dc8ac3258. -/

/-! A positive shortcut orbit whose multiplicative prefixes never contract
escapes every bounded interval, including on the ordinary orbit. -/
namespace CollatzConjecture.TriplingPrefixEscape

open Function

/-- Every shortcut period of positive length has a strictly contracting
multiplicative part, since its numerator is odd and its denominator even. -/
theorem periodic_slope_lt {x p : ℕ} (hp : 0 < p) (hper : shortcutStep^[p] x = x) :
    shortcutSlope p x < 2^p := by
  have hl := (shortcutIterate_add_one_bounds p x).1
  rw [hper] at hl
  have hle : shortcutSlope p x ≤ 2^p := Nat.le_of_mul_le_mul_right hl (by omega)
  have ho : Odd (shortcutSlope p x) := by
    rw [shortcutSlope_eq_three_pow]
    exact (by decide : Odd (3:ℕ)).pow
  have he : 2 ∣ (2:ℕ)^p := dvd_pow_self _ hp.ne'
  exact lt_of_le_of_ne hle (fun eq => ho.not_two_dvd_nat (eq ▸ he))

private theorem repeated_laps {x p : ℕ} (hper : shortcutStep^[p] x = x) (r : ℕ) :
    shortcutStep^[p*r] x=x ∧ shortcutSlope (p*r) x=(shortcutSlope p x)^r := by
  induction r with
  | zero => simp [shortcutSlope]
  | succ r ih =>
    rw [Nat.mul_succ,iterate_add_apply,shortcutSlope_add,ih.1,ih.2,pow_succ]
    exact ⟨by rw [hper,ih.1],rfl⟩

private theorem dominated_powers (a b c : ℕ) (h : a < b) (hc : 0 < c) :
    ∃ r, c*a^r < b^r := by
  have hb : (0:ℚ) < b := by exact_mod_cast Nat.zero_lt_of_lt h
  have hc' : (0:ℚ) < c := by exact_mod_cast hc
  have hab : (a:ℚ)/b < 1 := (div_lt_one hb).2 (by exact_mod_cast h)
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (show (0:ℚ) < 1/c by positivity) hab
  rw [div_pow,div_lt_div_iff₀ (pow_pos hb _) hc',one_mul,mul_comm] at hr
  exact ⟨r,by exact_mod_cast hr⟩

/-- No prefix of an orbit with permanently noncontracting slope can
enter a shortcut cycle. -/
theorem no_repeated_state {n : ℕ} (h : ∀ i, 2^i ≤ shortcutSlope i n) {i j : ℕ}
    (hi : i<j) : shortcutStep^[i] n ≠ shortcutStep^[j] n := by
  intro eq
  let p := j-i
  let x := shortcutStep^[i] n
  have hp : 0<p := by dsimp [p]; omega
  have hper : shortcutStep^[p] x=x := by
    change shortcutStep^[p] (shortcutStep^[i] n)=shortcutStep^[i] n
    rw [← iterate_add_apply,show p+i=j by dsimp [p]; omega,← eq]
  obtain ⟨r,hr⟩ := dominated_powers _ _ (shortcutSlope i n) (periodic_slope_lt hp hper)
    (shortcutSlope_pos _ _)
  have hb := h (i+p*r)
  rw [pow_add,pow_mul,shortcutSlope_add] at hb
  change 2^i * (2^p)^r ≤ shortcutSlope i n * shortcutSlope (p*r) x at hb
  rw [(repeated_laps hper r).2] at hb
  have hbase : (2^p)^r ≤ 2^i*(2^p)^r :=
    by simpa using Nat.mul_le_mul_right ((2^p)^r) (Nat.one_le_two_pow (n := i))
  exact (Nat.not_lt_of_ge (hbase.trans hb)) hr

/-- The shortcut orbit eventually stays strictly above each threshold. -/
theorem shortcut_escape {n : ℕ} (h : ∀ i, 2^i ≤ shortcutSlope i n) :
    ∀ K, ∃ I, ∀ i ≥ I, K < shortcutStep^[i] n := by
  have hunb : ∀ B, ∃ m, B < shortcutStep^[m] n := by
    intro B
    by_contra! hB
    let g : ℕ → Fin (B+1) := fun m => ⟨shortcutStep^[m] n, by have := hB m; omega⟩
    obtain ⟨i,j,hij,eq⟩ := Finite.exists_ne_map_eq_of_infinite g
    have he : shortcutStep^[i] n=shortcutStep^[j] n := congrArg Fin.val eq
    rcases Nat.lt_or_gt_of_ne hij with lt|gt
    · exact no_repeated_state h lt he
    · exact no_repeated_state h gt he.symm
  intro K
  obtain ⟨j,_,last⟩ := exists_last_visit_of_unbounded (le_max_left n K) hunb
  exact ⟨j+1,fun i hi => lt_of_le_of_lt (le_max_right n K) (last i (by omega))⟩

/-- The official ordinary orbit has the same escape conclusion. -/
theorem ordinary_escape {n : ℕ} (h : ∀ i, 2^i ≤ shortcutSlope i n) :
    ∀ K, ∃ I, ∀ i ≥ I, K < collatzStep^[i] n := by
  have hunb : ∀ K, ∃ m, K < collatzStep^[m] n := by
    intro K
    obtain ⟨I,hI⟩ := shortcut_escape h K
    obtain ⟨m,hm⟩ := exists_collatzIterate_eq_shortcutIterate I n
    exact ⟨m,hm ▸ hI I le_rfl⟩
  intro K
  obtain ⟨j,_,last⟩ := exists_last_visit_of_unbounded (le_max_left n K) hunb
  exact ⟨j+1,fun i hi => lt_of_le_of_lt (le_max_right n K) (last i (by omega))⟩

/-- The persistent slope test produces the ledger's ordinary unbounded-orbit predicate. -/
theorem unbounded_of_all_prefixes {n : ℕ} (h : ∀ i, 2^i ≤ shortcutSlope i n) :
    HasUnboundedOrbit n := by
  intro B
  obtain ⟨I,escape⟩ := ordinary_escape h B
  exact ⟨I,escape I le_rfl⟩

theorem bounded_has_contracting_prefix {n : ℕ} (hb : HasBoundedOrbit n) :
    ∃ i, shortcutSlope i n < 2^i := by
  by_contra! h
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).1 (unbounded_of_all_prefixes h) hb

/-- Under the official no-divergence half, every positive start has a
finite strictly contracting parity prefix. -/
theorem exists_contracting_prefix (H : NoDivergentOrbit) {n : ℕ} (hn : 0<n) :
    ∃ i, shortcutSlope i n < 2^i := by
  exact bounded_has_contracting_prefix (H n hn)

end CollatzConjecture.TriplingPrefixEscape

/-! Natural centers of the cofinal mixed closure of one physical request ray. -/
namespace CollatzConjecture.FullHorizonOccupancy

open TriplingOneFamilySparseRequests

/-- Arbitrarily large physical parents whose sources survive their own inclusive
binary horizons and whose parents match the specified mixed observation. -/
def RayCenterCofinal (r : RequestRay) (c e j : ℕ) : Prop :=
  ∀ K, ∃ t, K < parent r t ∧ parent r t ≡ c [MOD 2^j] ∧
    parent r t ≡ c [MOD 3^e] ∧ Live (source r t)

theorem RayCenterCofinal.mono {r : RequestRay} {c e j J : ℕ}
    (hp : RayCenterCofinal r c e J) (hj : j≤J) : RayCenterCofinal r c e j := by
  intro K
  obtain ⟨t,hK,h₂,h₃,alive⟩ := hp K
  exact ⟨t,hK,h₂.of_dvd (pow_dvd_pow 2 hj),h₃,alive⟩

private theorem mixed_congruence {a b j e : ℕ}
    (h₂ : a ≡ b [MOD 2^j]) (h₃ : a ≡ b [MOD 3^e]) :
    a ≡ b [MOD 2^j*3^e] := by
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (((show Nat.Coprime 2 3 by decide).pow_left j).pow_right e)).mp ⟨h₂,h₃⟩

private theorem affine_ge (a b t : ℕ) (hb : 0<b) : t ≤ a+b*t := by
  have H : t ≤ b*t := by simpa using Nat.mul_le_mul_right t hb
  omega

/-- In the range of a natural center above the base, arbitrarily fine mixed
cofinal occupancy forces an actual cofactor and noncontraction of *every*
prefix of its original source. Conversely those prefix tests give arbitrarily
large live parents at each precision by the full-horizon progression theorem. -/
theorem natural_ray_center_iff (r : RequestRay) (c E e : ℕ)
    (hD : 0 < r.parentStride) (hB : 0 < r.sourceStride)
    (hsmooth : r.parentStride ∣ 2^E*3^e) (hc : r.parentBase ≤ c) :
    (∀ j, RayCenterCofinal r c e j) ↔
      ∃ t₀, parent r t₀ = c ∧ ∀ i, 2^i ≤ shortcutSlope i (source r t₀) := by
  constructor
  · intro all
    obtain ⟨u,_,hy,hz,_⟩ := all E 0
    have hcenter : parent r u ≡ c [MOD r.parentStride] :=
      (mixed_congruence hy hz).of_dvd hsmooth
    have hbase : parent r u ≡ r.parentBase [MOD r.parentStride] :=
      Nat.add_modulus_mul_modEq_iff.mpr .rfl
    obtain ⟨t₀, he⟩ := (Nat.modEq_iff_exists_eq_add hc).mp (hbase.symm.trans hcenter)
    have ht₀ : parent r t₀ = c := he.symm
    refine ⟨t₀, ht₀, ?_⟩
    intro i
    by_contra! hcontract
    let cap := max (2^(i-1)-1) (offset i (source r t₀)/(2^i-shortcutSlope i (source r t₀)))
    obtain ⟨t,large,dy,tri,alive⟩ := all (E+i) (parent r cap)
    have ht : cap<t := by
      by_contra! h
      exact large.not_ge (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
    have hdiv : r.parentStride*2^i ∣ 2^(E+i)*3^e := by
      rw [show 2^(E+i)*3^e = (2^E*3^e)*2^i by rw [pow_add]; ring]
      exact Nat.mul_dvd_mul_right hsmooth (2^i)
    have hpar := (mixed_congruence dy tri).of_dvd hdiv
    rw [← ht₀] at hpar
    have htmod : t ≡ t₀ [MOD 2^i] :=
      Nat.ModEq.mul_left_cancel' hD.ne' (Nat.ModEq.add_left_cancel' r.parentBase hpar)
    have hsmod : source r t ≡ source r t₀ [MOD 2^i] :=
      (htmod.mul_left r.sourceStride).add_left r.sourceBase
    have hsmall : source r t ≤ cap := contracting_bound hsmod hcontract alive
    exact (ht.trans_le (affine_ge r.sourceBase r.sourceStride t hB)).not_ge hsmall
  · rintro ⟨t₀,ht₀,hprefix⟩ j K
    let m := 2^j*3^e
    have hm : 0 < m := by dsimp [m]; positivity
    have hq : 0 < r.sourceStride*m := Nat.mul_pos hB hm
    have cofinal := (progression_iff (source r t₀) (r.sourceStride*m) hq).2
      (fun i _ => hprefix i)
    obtain ⟨n, large, hmod, alive⟩ := cofinal (max (source r t₀) (source r K))
    obtain ⟨z, hz⟩ := (Nat.modEq_iff_exists_eq_add (show source r t₀ ≤ n by omega)).mp hmod.symm
    let t := t₀+m*z
    have hn : n = source r t := by rw [hz]; dsimp [t,source]; ring
    have ht : K < t := by
      by_contra! h
      have hle : source r t ≤ source r K := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
      omega
    have htmod : t ≡ t₀ [MOD m] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
    have hpar : parent r t ≡ parent r t₀ [MOD m] :=
      (htmod.mul_left r.parentStride).add_left r.parentBase
    rw [ht₀] at hpar
    exact ⟨t, ht.trans_le (affine_ge r.parentBase r.parentStride t hD),
      hpar.of_dvd (dvd_mul_right _ _), hpar.of_dvd (dvd_mul_left _ _), hn ▸ alive⟩

/-- Equivalent formulation using arbitrarily high binary precision. -/
theorem arbitrarily_deep_ray_center_iff (r : RequestRay) (c E e : ℕ)
    (hD : 0 < r.parentStride) (hB : 0 < r.sourceStride)
    (hsmooth : r.parentStride ∣ 2^E*3^e) (hc : r.parentBase ≤ c) :
    (∀ j, ∃ J ≥ j, RayCenterCofinal r c e J) ↔
      ∃ t₀, parent r t₀ = c ∧ ∀ i, 2^i ≤ shortcutSlope i (source r t₀) := by
  rw [← natural_ray_center_iff r c E e hD hB hsmooth hc]
  exact ⟨fun h j => by obtain ⟨J,hj,hJ⟩ := h j; exact hJ.mono hj,
    fun h j => ⟨j, le_rfl, h j⟩⟩

#print axioms natural_ray_center_iff
#print axioms arbitrarily_deep_ray_center_iff

end CollatzConjecture.FullHorizonOccupancy

/-! Natural parent centers in the cofinal mixed sparse support. Shrinking
dyadic neighborhoods select one persistent row of the finite request table.
Smooth parent strides then recover its actual cofactor. -/
namespace CollatzConjecture.FullHorizonOccupancy
open TriplingOneFamilySparseRequests

private theorem persistent_member {α : Type*} (P : α → ℕ → Prop)
    (down : ∀ r i j, i≤j → P r j → P r i) (xs : List α)
    (each : ∀ j, ∃ r∈xs, P r j) : ∃ r∈xs, ∀ j, P r j := by
  classical
  induction xs with
  | nil => simpa using each 0
  | cons r rs ih =>
    by_cases per : ∀ j, P r j
    · exact ⟨r,List.mem_cons_self,per⟩
    · obtain ⟨failed,hfail⟩ := Classical.not_forall.mp per
      have rest : ∀ j, ∃ s∈rs, P s j := by
        intro j
        obtain ⟨s,mem,atBoth⟩ := each (max j failed)
        rcases List.mem_cons.mp mem with rfl | mem
        · exact False.elim (hfail (down _ _ _ (Nat.le_max_right _ _) atBoth))
        · exact ⟨s,mem,down _ _ _ (Nat.le_max_left _ _) atBoth⟩
      obtain ⟨s,mem,allDepths⟩ := ih rest
      exact ⟨s,List.mem_cons_of_mem _ mem,allDepths⟩

private def atScale (r : RequestRay) (c e j : ℕ) : Prop :=
  ∃ t, j < parent r t ∧ parent r t ≡ c [MOD 2^j] ∧
    parent r t ≡ c [MOD 3^e] ∧ Live (source r t)

private theorem atScale_down (r : RequestRay) (c e i j : ℕ) (h : i ≤ j)
    (w : atScale r c e j) : atScale r c e i := by
  obtain ⟨t,ht,hdy,hter,hl⟩ := w
  exact ⟨t,h.trans_lt ht,hdy.of_dvd (pow_dvd_pow 2 h),hter,hl⟩

private theorem adjoint_depth (r : RequestRay) (c e : ℕ) (allDepths : ∀ j, atScale r c e j)
    (j : ℕ) : RayCenterCofinal r c e j := by
  intro K
  obtain ⟨t,hl,dy,ter,alive⟩ := allDepths (max j K)
  exact ⟨t,(Nat.le_max_right _ _).trans_lt hl,
    dy.of_dvd (pow_dvd_pow 2 (Nat.le_max_left _ _)),ter,alive⟩

private theorem center_profile (r : RequestRay) {t : ℕ}
    (hb : r.parentBase%144=10) (hd : 144 ∣ r.parentStride) : parent r t % 144 = 10 := by
  obtain ⟨d,he⟩ := hd
  simp [parent,he,Nat.mul_assoc,Nat.add_mod,hb]

private theorem finite_parent_base_bound (rays : List RequestRay) :
    ∃ B, ∀ r∈rays, r.parentBase ≤ B := by
  induction rays with
  | nil => exact ⟨0,by simp⟩
  | cons r rs ih =>
    obtain ⟨B,bound⟩ := ih
    refine ⟨max r.parentBase B,fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Nat.le_max_left _ _
    · exact (bound _ hs).trans (Nat.le_max_right _ _)

/-- Cofinal occupancy at every dyadic depth around the same natural center
comes from one physical request ray at all depths simultaneously. -/
theorem same_ray_at_every_depth (rays : List RequestRay) (c e : ℕ)
    (profile : FixedProfile rays) :
    (∀ j, MixedOccupancy rays j c (3^e) c) ↔
      ∃ r∈rays, ∀ j, RayCenterCofinal r c e j := by
  constructor
  · intro occupied
    obtain ⟨B,above⟩ := finite_parent_base_bound rays
    have each : ∀ j, ∃ r∈rays, atScale r c e j := by
      intro j
      obtain ⟨p,hu,hcyl,hsparse⟩ := occupied j (max B j)
      have hn : sparse (fun n => n.log2+1) rays p=true := by
        rwa [← sparse_size_eq_log2]
      obtain ⟨r,hr,t,_,rfl,_,surv⟩ := sparse_iff.mp hn
      have hb := above r hr
      have hsource := (profile r hr).1
      have ht : 0<t := by
        cases t with
        | zero => simp [parent] at hu; omega
        | succ t => omega
      have pos : 0<source r t := by unfold source; positivity
      refine ⟨r,hr,t,(Nat.le_max_right _ _).trans_lt hu,?_,?_,
        (live_iff_drops pos).2 surv⟩
      · exact hcyl (2^j,c) (by simp)
      · exact hcyl (3^e,c) (by simp)
    obtain ⟨r,hr,all⟩ := persistent_member (fun r j => atScale r c e j)
      (fun r i j => atScale_down r c e i j) rays each
    exact ⟨r,hr,adjoint_depth r c e all⟩
  · rintro ⟨r,hr,all⟩ j K
    obtain ⟨t,large,dy,ter,alive⟩ := all j K
    obtain ⟨_,hp,hb,hd⟩ := profile r hr
    refine ⟨parent r t,large,?_,?_⟩
    · simpa [ParentCylinder] using And.intro dy ter
    · rw [sparse_size_eq_log2]
      exact sparse_of_request hr hp (center_profile r hb hd) ((live_iff_drops alive.1).1 alive)

/-- Exact characterization of the ordinary natural centers lying in every
dyadic neighborhood of the cofinal sparse support, at full ternary precision.
Every such center is an actual parent, and the source is the same at every
prefix length. -/
theorem natural_sparse_center_iff (rays : List RequestRay) (c E e : ℕ)
    (profile : FixedProfile rays) (smooth : ∀ r∈rays, r.parentStride ∣ 2^E*3^e)
    (above : ∀ r∈rays, r.parentBase ≤ c) :
    (∀ j, MixedOccupancy rays j c (3^e) c) ↔
      ∃ r∈rays, ∃ t, parent r t=c ∧ ∀ i, 2^i ≤ shortcutSlope i (source r t) := by
  rw [same_ray_at_every_depth rays c e profile]
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨hs,hp,_⟩ := profile r hr
    exact ⟨r,hr,(natural_ray_center_iff r c E e hp hs (smooth r hr) (above r hr)).1 h⟩
  · rintro ⟨r,hr,t,he,test⟩
    obtain ⟨hs,hp,_⟩ := profile r hr
    exact ⟨r,hr,(natural_ray_center_iff r c E e hp hs (smooth r hr) (above r hr)).2
      ⟨t,he,test⟩⟩

/-- A natural center yields a particular positive original source whose
ordinary Collatz orbit eventually stays above every fixed bound. -/
theorem actual_escape_of_natural_center (rays : List RequestRay) (c E e : ℕ)
    (profile : FixedProfile rays) (smooth : ∀ r∈rays, r.parentStride ∣ 2^E*3^e)
    (above : ∀ r∈rays, r.parentBase ≤ c) (center : ∀ j, MixedOccupancy rays j c (3^e) c) :
    ∃ r∈rays, ∃ t, parent r t=c ∧ 0<source r t ∧
      ∀ K, ∃ I, ∀ i ≥ I, K < collatzStep^[i] (source r t) := by
  obtain ⟨r,hr,t,he,test⟩ := (natural_sparse_center_iff rays c E e profile smooth above).1 center
  have hn : 0<source r t := by
    by_contra! zero
    have hz : source r t=0 := by omega
    have h := test 1
    rw [hz] at h
    exact (by decide : ¬(2^1 ≤ shortcutSlope 1 0)) h
  exact ⟨r,hr,t,he,hn,TriplingPrefixEscape.ordinary_escape test⟩

/-- A cofinal mixed support center at an ordinary natural parent contradicts
the ledger's no-divergence assertion. -/
theorem not_noDivergentOrbit_of_natural_center (rays : List RequestRay) (c E e : ℕ)
    (profile : FixedProfile rays) (smooth : ∀ r∈rays, r.parentStride ∣ 2^E*3^e)
    (above : ∀ r∈rays, r.parentBase ≤ c) (center : ∀ j, MixedOccupancy rays j c (3^e) c) :
    ¬NoDivergentOrbit := by
  obtain ⟨r,_,t,_,hp,escape⟩ := actual_escape_of_natural_center rays c E e profile smooth above center
  intro bounded
  obtain ⟨B,hB⟩ := bounded (source r t) hp
  obtain ⟨I,hI⟩ := escape B
  exact (Nat.not_lt_of_ge (hB I)) (hI I le_rfl)

open TriplingMersenneSupport TriplingPaperStrideBounds

/-- The original decoded paper table has 3^16 as a sufficient ternary modulus
and 2^45·3^16 as a common multiple of its parent strides. -/
theorem paper_natural_center_iff (c : ℕ) (above : ∀ r∈paperRequests, r.parentBase≤c) :
    (∀ j, MixedOccupancy paperRequests j c (3^16) c) ↔
      ∃ r∈paperRequests, ∃ t, parent r t=c ∧ ∀ i, 2^i ≤ shortcutSlope i (source r t) :=
  natural_sparse_center_iff paperRequests c 45 16 physical_profile
    (fun _ hr => (every_paper_ray hr).2.2.2.2) above

/-- Under no divergence, every sufficiently large ordinary paper parent has
a finite binary depth at which its cofinal sparse cylinder is empty. -/
theorem paper_missing_depth_of_noDivergentOrbit (H : NoDivergentOrbit) (c : ℕ)
    (above : ∀ r∈paperRequests, r.parentBase≤c) :
    ∃ j, ¬ MixedOccupancy paperRequests j c (3^16) c := by
  by_contra! allDepths
  exact not_noDivergentOrbit_of_natural_center paperRequests c 45 16 physical_profile
    (fun _ hr => (every_paper_ray hr).2.2.2.2) above allDepths H

#print axioms actual_escape_of_natural_center
#print axioms not_noDivergentOrbit_of_natural_center
#print axioms paper_natural_center_iff
#print axioms paper_missing_depth_of_noDivergentOrbit
#print axioms same_ray_at_every_depth
#print axioms natural_sparse_center_iff
end CollatzConjecture.FullHorizonOccupancy

/-! Recognizing every natural center after moving the ray base one stride back. -/
namespace CollatzConjecture.FullHorizonOccupancy

open TriplingOneFamilySparseRequests

/-- A representative in the first stride of a ray is the least natural number
in its stride class. This removes any lower bound on the observed center. -/
theorem normalized_ray_center_iff (r : RequestRay) (c E e : ℕ)
    (hD : 0 < r.parentStride) (hB : 0 < r.sourceStride)
    (hsmooth : r.parentStride ∣ 2^E*3^e) (hbase : r.parentBase < r.parentStride) :
    (∀ j, RayCenterCofinal r c e j) ↔
      ∃ t, parent r t = c ∧ ∀ i, 2^i ≤ shortcutSlope i (source r t) := by
  constructor
  · intro all
    obtain ⟨t,_,h₂,h₃,_⟩ := all E 0
    have cop : (2^E).Coprime (3^e) :=
      ((show Nat.Coprime 2 3 by decide).pow_left E).pow_right e
    have joint := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h₂,h₃⟩
    have ray : parent r t ≡ r.parentBase [MOD r.parentStride] :=
      Nat.add_modulus_mul_modEq_iff.mpr .rfl
    have residue : r.parentBase % r.parentStride = c % r.parentStride :=
      ray.symm.trans (joint.of_dvd hsmooth)
    rw [Nat.mod_eq_of_lt hbase] at residue
    have hc : r.parentBase ≤ c := by rw [residue]; exact Nat.mod_le _ _
    exact (natural_ray_center_iff r c E e hD hB hsmooth hc).mp all
  · rintro ⟨t,he,hs⟩
    have hc : r.parentBase ≤ c := he ▸ Nat.le_add_right _ _
    exact (natural_ray_center_iff r c E e hD hB hsmooth hc).mpr ⟨t,he,hs⟩

/-- The same affine request, written from one earlier cofactor. Both subtractions
are exact under the corresponding lower bounds on the supplied bases. -/
def predecessorRay (r : RequestRay) : RequestRay :=
  ⟨r.sourceBase-r.sourceStride, r.sourceStride,
   r.parentBase-r.parentStride, r.parentStride⟩

theorem predecessor_source_succ (r : RequestRay) (hs : r.sourceStride≤r.sourceBase) (t : ℕ) :
    source (predecessorRay r) (t+1) = source r t := by
  simp only [source,predecessorRay,Nat.mul_succ]
  omega

theorem predecessor_parent_succ (r : RequestRay) (hp : r.parentStride≤r.parentBase) (t : ℕ) :
    parent (predecessorRay r) (t+1) = parent r t := by
  simp only [parent,predecessorRay,Nat.mul_succ]
  omega

/-- The single extra cofactor never affects cofinal occupancy at any fixed
mixed precision. The distinct source and parent bounds are both explicit. -/
theorem predecessor_cofinal_iff (r : RequestRay) (c e j : ℕ)
    (hs : r.sourceStride≤r.sourceBase) (hp : r.parentStride≤r.parentBase) :
    RayCenterCofinal r c e j ↔ RayCenterCofinal (predecessorRay r) c e j := by
  constructor
  · intro cofinal K
    obtain ⟨t,large,h₂,h₃,alive⟩ := cofinal K
    exact ⟨t+1, by simpa only [predecessor_parent_succ r hp] using large,
      by simpa only [predecessor_parent_succ r hp] using h₂,
      by simpa only [predecessor_parent_succ r hp] using h₃,
      by simpa only [predecessor_source_succ r hs] using alive⟩
  · intro cofinal K
    obtain ⟨t,large,h₂,h₃,alive⟩ := cofinal (max K (parent (predecessorRay r) 0))
    cases t with
    | zero => omega
    | succ t =>
      rw [predecessor_parent_succ r hp t] at large h₂ h₃
      rw [predecessor_source_succ r hs t] at alive
      exact ⟨t, by omega, h₂, h₃, alive⟩

/-- For any natural physical parent, the closure of the original ray is exactly
the all-prefix test at the unique compatible cofactor of the normalized ray. -/
theorem predecessor_ray_center_iff (r : RequestRay) (c E e : ℕ)
    (hD : 0 < r.parentStride) (hB : 0 < r.sourceStride)
    (hsmooth : r.parentStride ∣ 2^E*3^e)
    (hs : r.sourceStride≤r.sourceBase) (hp : r.parentStride≤r.parentBase)
    (hp2 : r.parentBase<2*r.parentStride) :
    (∀ j, RayCenterCofinal r c e j) ↔
      ∃ t, parent (predecessorRay r) t = c ∧
        ∀ i, 2^i ≤ shortcutSlope i (source (predecessorRay r) t) := by
  have hbase : (predecessorRay r).parentBase < (predecessorRay r).parentStride := by
    simp only [predecessorRay]
    omega
  exact (forall_congr' (fun j => predecessor_cofinal_iff r c e j hs hp)).trans
    (normalized_ray_center_iff (predecessorRay r) c E e hD hB hsmooth hbase)

#print axioms normalized_ray_center_iff
#print axioms predecessor_cofinal_iff
#print axioms predecessor_ray_center_iff

end CollatzConjecture.FullHorizonOccupancy

/-! Natural centers without a base threshold. Moving each parent back one
stride gives a reduced representative. A finite contraction certificate at
the one added source excludes spurious cofactor-zero witnesses. -/
namespace CollatzConjecture.FullHorizonOccupancy
open TriplingOneFamilySparseRequests

/-- The one-step rewind is valid, and its parent lies in the first stride. -/
def RewindBounds (rays : List RequestRay) : Prop := ∀ r∈rays,
  r.sourceStride≤r.sourceBase ∧ r.parentStride≤r.parentBase ∧ r.parentBase<2*r.parentStride

/-- On each added predecessor source one finite prefix contracts. -/
def RewoundContracts (rays : List RequestRay) : Prop := ∀ r∈rays, ∃ i,
  shortcutSlope i (r.sourceBase-r.sourceStride) < 2^i

/-- Without any lower bound on the observed natural parent, the persistent
source test is exact on the one-step normalized table. -/
theorem all_centers_normalized_iff (rays : List RequestRay) (c E e : ℕ)
    (profile : FixedProfile rays) (smooth : ∀ r∈rays, r.parentStride ∣ 2^E*3^e)
    (bounds : RewindBounds rays) :
    (∀ j, MixedOccupancy rays j c (3^e) c) ↔
      ∃ r∈rays, ∃ t, parent (predecessorRay r) t=c ∧
        ∀ i, 2^i ≤ shortcutSlope i (source (predecessorRay r) t) := by
  rw [same_ray_at_every_depth rays c e profile]
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨b,d,_⟩ := profile r hr
    obtain ⟨hs,hp,small⟩ := bounds r hr
    exact ⟨r,hr,(predecessor_ray_center_iff r c E e d b (smooth r hr) hs hp small).1 h⟩
  · rintro ⟨r,hr,t,hit,test⟩
    obtain ⟨b,d,_⟩ := profile r hr
    obtain ⟨hs,hp,small⟩ := bounds r hr
    exact ⟨r,hr,(predecessor_ray_center_iff r c E e d b (smooth r hr) hs hp small).2
      ⟨t,hit,test⟩⟩

/-- Rewound contractions give actual parent and source witnesses on the
unshifted table, at all natural centers including those below other bases. -/
theorem all_natural_centers_iff (rays : List RequestRay) (c E e : ℕ)
    (profile : FixedProfile rays) (smooth : ∀ r∈rays, r.parentStride ∣ 2^E*3^e)
    (bounds : RewindBounds rays) (rewound : RewoundContracts rays) :
    (∀ j, MixedOccupancy rays j c (3^e) c) ↔
      ∃ r∈rays, ∃ t, parent r t=c ∧ ∀ i, 2^i ≤ shortcutSlope i (source r t) := by
  rw [all_centers_normalized_iff rays c E e profile smooth bounds]
  constructor
  · rintro ⟨r,hr,t,hit,test⟩
    obtain ⟨hs,hp,_⟩ := bounds r hr
    cases t with
    | zero =>
      obtain ⟨i,con⟩ := rewound r hr
      exact False.elim ((Nat.not_le_of_gt con)
        (by simpa only [source,predecessorRay,Nat.mul_zero,Nat.add_zero] using test i))
    | succ t =>
      rw [predecessor_parent_succ r hp t] at hit
      simp only [predecessor_source_succ r hs t] at test
      exact ⟨r,hr,t,hit,test⟩
  · rintro ⟨r,hr,t,hit,test⟩
    obtain ⟨hs,hp,_⟩ := bounds r hr
    exact ⟨r,hr,t+1,(predecessor_parent_succ r hp t).trans hit,by
      simpa only [predecessor_source_succ r hs t] using test⟩

/-- Every natural accumulation center belongs to the original sparse set. -/
theorem sparse_of_all_centers (rays : List RequestRay) (c E e : ℕ)
    (profile : FixedProfile rays) (smooth : ∀ r∈rays, r.parentStride ∣ 2^E*3^e)
    (bounds : RewindBounds rays) (rewound : RewoundContracts rays)
    (center : ∀ j, MixedOccupancy rays j c (3^e) c) :
    sparse Nat.size rays c=true := by
  obtain ⟨r,hr,t,hit,test⟩ := (all_natural_centers_iff rays c E e profile smooth bounds rewound).1 center
  obtain ⟨b,d,base,dvd⟩ := profile r hr
  obtain ⟨m,hm⟩ := dvd
  have hprof : parent r t%144=10 := by simp [parent,hm,Nat.mul_assoc,Nat.add_mod,base]
  have hsrc : 0<source r t := b.trans_le ((bounds r hr).1.trans (Nat.le_add_right _ _))
  have alive : Live (source r t) := ⟨hsrc,fun i _ => prefix_no_drop .rfl (test i)⟩
  rw [←hit,sparse_size_eq_log2]
  exact sparse_of_request hr d hprof ((live_iff_drops hsrc).1 alive)

/-- Noncofinality at some binary depth leaves a deeper cylinder meeting the
predicate at most in its natural center. This elementary fact also applies to
small isolated sparse parents. -/
theorem isolate_of_noncofinal (rays : List RequestRay) (c e : ℕ)
    (notAll : ¬∀ j, MixedOccupancy rays j c (3^e) c) :
    ∃ j, ∀ p, p ≡ c [MOD 2^j] → p ≡ c [MOD 3^e] → sparse Nat.size rays p=true → p=c := by
  obtain ⟨j,hj⟩ := Classical.not_forall.mp notAll
  change ¬∀ K, ∃ p, K<p ∧ ParentCylinder [(2^j,c),(3^e,c)] p ∧ sparse Nat.size rays p=true at hj
  push Not at hj
  obtain ⟨K,limits⟩ := hj
  let J := max j (max K c)
  refine ⟨J,fun p dy ter sp => ?_⟩
  have hJ : j≤J := Nat.le_max_left _ _
  have small : p≤K := by
    by_contra! large
    have cell : ParentCylinder [(2^j,c),(3^e,c)] p := by
      simpa [ParentCylinder] using
        And.intro (dy.of_dvd (pow_dvd_pow 2 hJ)) ter
    exact (limits p large cell) sp
  have hK : K≤J := (Nat.le_max_left K c).trans (Nat.le_max_right _ _)
  have hc : c≤J := (Nat.le_max_right K c).trans (Nat.le_max_right _ _)
  change p % 2^J = c % 2^J at dy
  rwa [Nat.mod_eq_of_lt ((small.trans hK).trans_lt Nat.lt_two_pow_self),
    Nat.mod_eq_of_lt (hc.trans_lt Nat.lt_two_pow_self)] at dy

/-- Closedness at ordinary naturals: every outside natural parent has a mixed
cylinder disjoint from the entire original sparse set. -/
theorem empty_cylinder_of_not_sparse (rays : List RequestRay) (c E e : ℕ)
    (profile : FixedProfile rays) (smooth : ∀ r∈rays, r.parentStride ∣ 2^E*3^e)
    (bounds : RewindBounds rays) (rewound : RewoundContracts rays)
    (outside : sparse Nat.size rays c=false) :
    ∃ j, ∀ p, p ≡ c [MOD 2^j] → p ≡ c [MOD 3^e] → sparse Nat.size rays p=false := by
  have notAll : ¬∀ j, MixedOccupancy rays j c (3^e) c := by
    intro all
    have hit := sparse_of_all_centers rays c E e profile smooth bounds rewound all
    simp_all
  obtain ⟨j,isolate⟩ := isolate_of_noncofinal rays c e notAll
  refine ⟨j,fun p dy ter => ?_⟩
  cases sp : sparse Nat.size rays p with
  | false => rfl
  | true => have := isolate p dy ter sp; simp_all

/-- Under no divergence every natural center, including every actual sparse
parent, can be isolated. No contraction test on the predecessors is needed. -/
theorem all_centers_discrete_of_noDivergentOrbit (rays : List RequestRay) (c E e : ℕ)
    (profile : FixedProfile rays) (smooth : ∀ r∈rays, r.parentStride ∣ 2^E*3^e)
    (bounds : RewindBounds rays) (bounded : NoDivergentOrbit) :
    ∃ j, ∀ p, p ≡ c [MOD 2^j] → p ≡ c [MOD 3^e] → sparse Nat.size rays p=true → p=c := by
  apply isolate_of_noncofinal
  intro center
  obtain ⟨r,_,t,_,test⟩ := (all_centers_normalized_iff rays c E e profile smooth bounds).1 center
  have hp : 0<source (predecessorRay r) t := by
    by_contra! zero
    have eq : source (predecessorRay r) t=0 := by omega
    have h := test 1
    rw [eq] at h
    exact (by decide : ¬(2^1 ≤ shortcutSlope 1 0)) h
  obtain ⟨B,hB⟩ := bounded _ hp
  obtain ⟨i,large⟩ := TriplingPrefixEscape.unbounded_of_all_prefixes test B
  exact (Nat.not_lt_of_ge (hB i)) large

#print axioms all_natural_centers_iff
#print axioms sparse_of_all_centers
#print axioms isolate_of_noncofinal
#print axioms empty_cylinder_of_not_sparse
#print axioms all_centers_discrete_of_noDivergentOrbit

end CollatzConjecture.FullHorizonOccupancy

/-! Explicit dyadic precision for isolating a natural parent outside the
original sparse set. All logarithms in these bounds have base two. -/
namespace CollatzConjecture.FullHorizonOccupancy

/-- The additive part of a shortcut word depends only on its length up to
this uniform bound. -/
theorem offset_add_two_pow_le (i n : ℕ) : offset i n + 2^i ≤ 3^i := by
  have h := (shortcutIterate_add_one_bounds i n).2
  rw [Nat.mul_add,Nat.mul_one,affine_identity] at h
  omega

/-- A live source with a contracting prefix cannot exceed the uniform
ternary cutoff. This holds even if the prefix is beyond the source horizon. -/
theorem live_le_three_pow_of_contracting {n i : ℕ} (hl : Live n)
    (hc : shortcutSlope i n < 2^i) : n ≤ 3^i := by
  by_cases hi : i ≤ n.log2+1
  · have hstep := hl.2 i hi
    have low : (shortcutSlope i n+1)*n ≤ 2^i*n :=
      Nat.mul_le_mul_right n hc
    have upper := Nat.mul_le_mul_left (2^i) hstep
    rw [Nat.add_mul,Nat.one_mul] at low
    rw [affine_identity] at upper
    have := offset_add_two_pow_le i n
    omega
  · have small : n < 2^i := (Nat.log2_lt hl.1.ne').mp (by omega)
    exact small.le.trans (Nat.pow_le_pow_left (by decide) _)

/-- Parent-cylinder depth, given a table exponent E and a source horizon H. -/
def isolatingDepth (E H c C D : ℕ) : ℕ := E+2*H+(c+C+D+1).log2+2

theorem isolatingDepth_spec (E H c C D : ℕ) :
    E+H ≤ isolatingDepth E H c C D ∧
    c < 2^(isolatingDepth E H c C D) ∧
    C+D*3^H < 2^(isolatingDepth E H c C D) := by
  let P := (c+C+D+1).log2+1
  have hb : c+C+D+1 < 2^P := Nat.lt_log2_self
  have hJ : P+2*H ≤ isolatingDepth E H c C D := by dsimp [P,isolatingDepth]; omega
  have m₃ : 3^H ≤ 4^H := Nat.pow_le_pow_left (by decide) H
  have m₁ : 1 ≤ 4^H := Nat.one_le_pow _ _ (by decide)
  refine ⟨by dsimp [isolatingDepth]; omega,?_,?_⟩
  · exact (show c < 2^P by omega).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      C+D*3^H ≤ C*4^H+D*4^H := Nat.add_le_add
        (by simpa using Nat.mul_le_mul_left C m₁) (Nat.mul_le_mul_left _ m₃)
      _ = (C+D)*4^H := (Nat.add_mul _ _ _).symm
      _ < 2^P*4^H := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2^(P+2*H) := by rw [pow_add (2:ℕ) P (2*H),pow_mul (2:ℕ) 2 H]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hJ

private theorem log2_affine_le (a b c : ℕ) :
    (a+b*c).log2 ≤ (c+1).log2+(a+b+1).log2+1 := by
  by_cases hz : a+b*c=0
  · simp [hz]
  have h₁ : a+b+1 < 2^((a+b+1).log2+1) := Nat.lt_log2_self
  have h₂ : c+1 < 2^((c+1).log2+1) := Nat.lt_log2_self
  have small : a+b*c < 2^((c+1).log2+(a+b+1).log2+2) := by
    calc
      a+b*c < (c+1)*(a+b+1) := by nlinarith
      _ ≤ 2^((c+1).log2+1)*2^((a+b+1).log2+1) := Nat.mul_le_mul h₂.le h₁.le
      _ = _ := by rw [←pow_add]; congr 1; omega
  have hlog := (Nat.log2_lt hz).mpr small
  omega

/-- The source horizon needs at most one additional binary digit per
binary digit of c, up to a constant fixed by the ray table. -/
theorem source_horizon_log_bound (R A B c : ℕ) :
    max R ((A+B*c).log2+1) ≤ (c+1).log2+(R+(A+B+1).log2+2) := by
  have h := log2_affine_le A B c
  omega

/-- Three binary digits of isolation precision per binary digit of the
physical parent suffice, with an explicit additive table constant. -/
theorem isolatingDepth_log_bound (E R A B C D c : ℕ) :
    isolatingDepth E (max R ((A+B*c).log2+1)) c C D ≤
      3*(c+1).log2 + (E+2*(R+(A+B+1).log2+2)+(C+D+3).log2+3) := by
  have hh := source_horizon_log_bound R A B c
  have hg := log2_affine_le (C+D+1) 1 c
  rw [one_mul,show C+D+1+c=c+C+D+1 by omega,show C+D+1+1+1=C+D+3 by omega] at hg
  dsimp [isolatingDepth]
  omega

end CollatzConjecture.FullHorizonOccupancy

/-! A pointwise mixed separation test with explicit binary precision.
The test isolates the center even when it is the artificial first cofactor
of a backward shift. Membership at the center is checked on original rays. -/
namespace CollatzConjecture.FullHorizonOccupancy

open TriplingOneFamilySparseRequests

/-- Failure of the exact source test produces a contracting slope prefix
within that source's own binary length. -/
theorem contracting_prefix_of_not_live {n : ℕ} (hn : 0<n) (h : ¬Live n) :
    ∃ i ≤ n.log2+1, shortcutSlope i n < 2^i := by
  by_contra! good
  exact h ⟨hn, fun i hi => prefix_no_drop (Nat.ModEq.refl n) (good i hi)⟩

private theorem joint_parent {a c j e : ℕ} (h₂ : a ≡ c [MOD 2^j]) (h₃ : a ≡ c [MOD 3^e]) :
    a ≡ c [MOD 2^j*3^e] :=
  (Nat.modEq_and_modEq_iff_modEq_mul
    (((show Nat.Coprime 2 3 by decide).pow_left j).pow_right e)).mp ⟨h₂,h₃⟩

/-- The contracting-prefix budget H and the three inequalities on J ensure
that the only possible live parent in this mixed neighborhood is its center. -/
theorem isolate_ray_center_with_bound (r : RequestRay) (c E e H J M : ℕ)
    (hD : 0<r.parentStride) (hB : 0<r.sourceStride) (hbase : r.parentBase<r.parentStride)
    (hsmooth : r.parentStride ∣ 2^E*3^e)
    (hprefix : ∀ u, parent r u=c → ∃ i≤H, shortcutSlope i (source r u)<2^i)
    (hsmall : ∀ n i : ℕ, i≤H → Live n → shortcutSlope i n < 2^i → n≤M)
    (hdepth : E+H≤J) (hcenter : c<2^J)
    (hrange : r.parentBase+r.parentStride*M<2^J)
    (t : ℕ) (h₂ : parent r t ≡ c [MOD 2^J]) (h₃ : parent r t ≡ c [MOD 3^e])
    (hl : Live (source r t)) : parent r t=c := by
  have hE : E ≤ J := by omega
  have hjoint := joint_parent (h₂.of_dvd (pow_dvd_pow 2 hE)) h₃
  have hmod : parent r t ≡ c [MOD r.parentStride] := hjoint.of_dvd hsmooth
  have hbase' : parent r t ≡ r.parentBase [MOD r.parentStride] :=
    Nat.add_modulus_mul_modEq_iff.mpr .rfl
  have hres := hbase'.symm.trans hmod
  have hleast : r.parentBase ≤ c := by
    change r.parentBase % r.parentStride = c % r.parentStride at hres
    rw [Nat.mod_eq_of_lt hbase] at hres
    rw [hres]
    exact Nat.mod_le _ _
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add hleast).mp hres
  have hcu : parent r u=c := hu.symm
  obtain ⟨i,hi,hcontract⟩ := hprefix u hcu
  have hid : E+i≤J := by omega
  have hdiv : r.parentStride*2^i ∣ 2^(E+i)*3^e := by
    rw [show 2^(E+i)*3^e = (2^E*3^e)*2^i by rw [pow_add]; ring]
    exact Nat.mul_dvd_mul_right hsmooth (2^i)
  have hpar := (joint_parent (h₂.of_dvd (pow_dvd_pow 2 hid)) h₃).of_dvd hdiv
  rw [← hcu] at hpar
  have htu : t ≡ u [MOD 2^i] :=
    Nat.ModEq.mul_left_cancel' hD.ne' (Nat.ModEq.add_left_cancel' r.parentBase hpar)
  have hsu : source r t ≡ source r u [MOD 2^i] :=
    (htu.mul_left r.sourceStride).add_left r.sourceBase
  have hc' : shortcutSlope i (source r t)<2^i := (slope_eq_of_modEq hsu) ▸ hcontract
  have hslt : source r t ≤ M := hsmall _ _ hi hl hc'
  have ht : t ≤ source r t := by
    have hm : t≤r.sourceStride*t := by simpa using Nat.mul_le_mul_right t hB
    exact hm.trans (Nat.le_add_left _ _)
  have hplt : parent r t < 2^J :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left r.parentStride (ht.trans hslt)) _).trans_lt hrange
  change parent r t % 2^J = c % 2^J at h₂
  simpa only [Nat.mod_eq_of_lt hplt,Nat.mod_eq_of_lt hcenter] using h₂

theorem isolate_ray_center (r : RequestRay) (c E e H J : ℕ)
    (hD : 0<r.parentStride) (hB : 0<r.sourceStride) (hbase : r.parentBase<r.parentStride)
    (hsmooth : r.parentStride ∣ 2^E*3^e)
    (hprefix : ∀ u, parent r u=c → ∃ i≤H, shortcutSlope i (source r u)<2^i)
    (hdepth : E+H≤J) (hcenter : c<2^J)
    (hrange : r.parentBase+r.parentStride*3^H<2^J)
    (t : ℕ) (h₂ : parent r t ≡ c [MOD 2^J]) (h₃ : parent r t ≡ c [MOD 3^e])
    (hl : Live (source r t)) : parent r t=c :=
  isolate_ray_center_with_bound r c E e H J (3^H) hD hB hbase hsmooth hprefix
    (fun _ _ hi live hc => (live_le_three_pow_of_contracting live hc).trans
      (Nat.pow_le_pow_right (by decide) hi)) hdepth hcenter hrange t h₂ h₃ hl

/-- For a backward-shifted physical ray it suffices to exclude original
survivors at the center. No condition on the liveness of the added source is
required beyond its contracting prefix. -/
theorem original_ray_empty_neighborhood_with_bound (r : RequestRay) (c E e H J M : ℕ)
    (hD : 0<r.parentStride) (hB : 0<r.sourceStride)
    (hsmooth : r.parentStride ∣ 2^E*3^e) (hs : r.sourceStride≤r.sourceBase)
    (hp : r.parentStride≤r.parentBase) (hp2 : r.parentBase<2*r.parentStride)
    (hprefix : ∀ u, parent (predecessorRay r) u=c → ∃ i≤H,
      shortcutSlope i (source (predecessorRay r) u)<2^i)
    (hmiss : ∀ t, parent r t=c → ¬Live (source r t))
    (hsmall : ∀ n i : ℕ, i≤H → Live n → shortcutSlope i n < 2^i → n≤M)
    (hdepth : E+H≤J) (hcenter : c<2^J) (hrange : r.parentBase+r.parentStride*M<2^J)
    (t : ℕ) (h₂ : parent r t ≡ c [MOD 2^J]) (h₃ : parent r t ≡ c [MOD 3^e]) :
    ¬ Live (source r t) := by
  intro hl
  have hbase : (predecessorRay r).parentBase < (predecessorRay r).parentStride := by
    simp only [predecessorRay]; omega
  have hrange' : (predecessorRay r).parentBase+(predecessorRay r).parentStride*M<2^J := by
    simp only [predecessorRay]; omega
  apply hmiss t _ hl
  simpa only [predecessor_parent_succ r hp] using
    (isolate_ray_center_with_bound (predecessorRay r) c E e H J M hD hB hbase hsmooth hprefix
      hsmall hdepth hcenter hrange' (t+1) (by simpa only [predecessor_parent_succ r hp] using h₂)
      (by simpa only [predecessor_parent_succ r hp] using h₃)
      (by simpa only [predecessor_source_succ r hs] using hl))

theorem original_ray_empty_neighborhood (r : RequestRay) (c E e H J : ℕ)
    (hD : 0<r.parentStride) (hB : 0<r.sourceStride)
    (hsmooth : r.parentStride ∣ 2^E*3^e) (hs : r.sourceStride≤r.sourceBase)
    (hp : r.parentStride≤r.parentBase) (hp2 : r.parentBase<2*r.parentStride)
    (hprefix : ∀ u, parent (predecessorRay r) u=c → ∃ i≤H,
      shortcutSlope i (source (predecessorRay r) u)<2^i)
    (hmiss : ∀ t, parent r t=c → ¬Live (source r t))
    (hdepth : E+H≤J) (hcenter : c<2^J) (hrange : r.parentBase+r.parentStride*3^H<2^J)
    (t : ℕ) (h₂ : parent r t ≡ c [MOD 2^J]) (h₃ : parent r t ≡ c [MOD 3^e]) :
    ¬ Live (source r t) :=
  original_ray_empty_neighborhood_with_bound r c E e H J (3^H) hD hB hsmooth hs hp hp2
    hprefix hmiss (fun _ _ hi live hc => (live_le_three_pow_of_contracting live hc).trans
      (Nat.pow_le_pow_right (by decide) hi)) hdepth hcenter hrange t h₂ h₃

#print axioms contracting_prefix_of_not_live
#print axioms isolate_ray_center
#print axioms original_ray_empty_neighborhood

end CollatzConjecture.FullHorizonOccupancy

/-! At the first contracting prefix, accumulated affine error is controlled
by the prefix length times its own multiplier. This sharpens dyadic
isolation of outside parents to leading logarithmic coefficient one. -/
namespace CollatzConjecture.FullHorizonOccupancy

/-- A genuine drop at a smaller source persists at every larger start
with the same dyadic prefix, at the same physical clock. -/
theorem strict_drop_of_larger_modEq {i n n₀ : ℕ} (hn : n₀ ≤ n)
    (hm : n ≡ n₀ [MOD 2^i]) (hd : shortcutStep^[i] n₀ < n₀) :
    shortcutStep^[i] n < n := by
  have hlt : shortcutSlope i n₀ * n₀ < 2^i * n₀ :=
    (shortcutSlope_mul_le_shortcutIterate i n₀).trans_lt
      (Nat.mul_lt_mul_of_pos_left hd (by positivity))
  have hs : shortcutSlope i n₀ ≤ 2^i := by
    by_contra! bad
    exact hlt.not_ge (Nat.mul_le_mul_right _ bad.le)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hn).1 hm.symm
  rw [ht,shortcutIterate_add_pow]
  exact Nat.add_lt_add_of_lt_of_le hd (Nat.mul_le_mul_right _ hs)

/-- A witnessed drop within the smaller source's binary length excludes
every larger source on its dyadic prefix through the original full horizon. -/
theorem not_live_of_larger_modEq_drop {i n n₀ : ℕ} (hn : n₀ ≤ n)
    (hm : n ≡ n₀ [MOD 2^i]) (hi : i ≤ n₀.log2+1)
    (hd : shortcutStep^[i] n₀ < n₀) : ¬ Live n := by
  intro hl
  have h₀ : n₀ ≠ 0 := Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hd)
  have hlen : n₀.log2 ≤ n.log2 := (Nat.le_log2 hl.1.ne').2 ((Nat.log2_self_le h₀).trans hn)
  exact (strict_drop_of_larger_modEq hn hm hd).not_ge (hl.2 i (by omega))

private def multiplier (x : ℕ) : ℕ := if Even x then 1 else 3
private def addend (x : ℕ) : ℕ := if Even x then 0 else 1

private theorem append_slope (i n : ℕ) :
    shortcutSlope (i+1) n = shortcutSlope i n * multiplier (shortcutStep^[i] n) := by
  rw [shortcutSlope_add]
  simp [shortcutSlope,multiplier]

private theorem append_offset (i n : ℕ) :
    offset (i+1) n = multiplier (shortcutStep^[i] n) * offset i n +
      2^i * addend (shortcutStep^[i] n) := by
  let x := shortcutStep^[i] n
  have one_step : 2*shortcutStep x=multiplier x*x+addend x := by
    unfold shortcutStep multiplier addend
    split_ifs with he <;> rw [Nat.even_iff] at he <;> omega
  have h : 2^(i+1)*shortcutStep^[i+1] n =
      shortcutSlope (i+1) n*n + (multiplier x*offset i n+2^i*addend x) := by
    calc
      2^(i+1)*shortcutStep^[i+1] n = 2^i*(2*shortcutStep x) := by
        rw [pow_succ,Function.iterate_succ_apply']; dsimp [x]; ring
      _ = multiplier x*(2^i*x)+2^i*addend x := by rw [one_step]; ring
      _ = _ := by
        change multiplier x*(2^i*shortcutStep^[i] n)+2^i*addend x = _
        rw [affine_identity i n,append_slope]
        change _ = shortcutSlope i n*multiplier x*n + _
        ring
  rw [affine_identity (i+1) n] at h
  exact Nat.add_left_cancel h

/-- With every earlier prefix noncontracting, each odd step contributes
at most one third to the offset divided by the cumulative slope. -/
theorem first_prefix_offset_bound (i n : ℕ)
    (hpre : ∀ j < i, 2^j ≤ shortcutSlope j n) :
    3*offset i n ≤ i*shortcutSlope i n := by
  induction i with
  | zero => delta offset; simp [shortcutSlope]
  | succ i ih =>
    let x := shortcutStep^[i] n
    have hprior := ih (fun j hj => hpre j (by omega))
    have hlast := hpre i (by omega)
    have hstep : 3*addend x ≤ multiplier x := by
      unfold addend multiplier; split_ifs <;> decide
    rw [append_offset,append_slope]
    change 3*(multiplier x*offset i n+2^i*addend x) ≤ (i+1)*(shortcutSlope i n*multiplier x)
    calc
      _ = multiplier x*(3*offset i n)+2^i*(3*addend x) := by ring
      _ ≤ multiplier x*(i*shortcutSlope i n)+shortcutSlope i n*multiplier x :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hprior) (Nat.mul_le_mul hlast hstep)
      _ = _ := by ring

/-- The source bound applies to an arbitrary contracting prefix by taking
the earliest one first. It includes prefixes beyond the source horizon. -/
theorem live_le_first_contraction_bound {n i H : ℕ} (hl : Live n)
    (hc : shortcutSlope i n < 2^i) (hi : i ≤ H) : n ≤ (H+1)*2^H := by
  let bad : ℕ → Prop := fun j => shortcutSlope j n < 2^j
  have someBad : ∃ j, bad j := ⟨i,hc⟩
  let j := Nat.find someBad
  have hj : j ≤ i := Nat.find_min' someBad hc
  have first : ∀ v < j, 2^v ≤ shortcutSlope v n :=
    fun v hv => Nat.le_of_not_gt (Nat.find_min someBad hv)
  have con : shortcutSlope j n < 2^j := Nat.find_spec someBad
  have hjH : j ≤ H := hj.trans hi
  have estimate : n ≤ (j+1)*2^j := by
    by_cases inside : j≤n.log2+1
    · have low := Nat.mul_le_mul_right n con
      rw [Nat.succ_mul] at low
      have high := Nat.mul_le_mul_left (2^j) (hl.2 j inside)
      rw [affine_identity] at high
      have ho := first_prefix_offset_bound j n first
      have hn : n ≤ j*shortcutSlope j n := by omega
      exact hn.trans (Nat.mul_le_mul (by omega) con.le)
    · have hn : n < 2^j := (Nat.log2_lt hl.1.ne').mp (by omega)
      exact hn.le.trans (by simp)
  exact estimate.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hjH))

end CollatzConjecture.FullHorizonOccupancy

/-! Precision retained by the cofactor of a smooth affine parent map. -/
namespace CollatzConjecture.FullHorizonOccupancy

/-- Discarding E binary digits suffices to recover the required low bits
of the cofactor once both parent congruences are known. -/
theorem cofactors_same_prefix {C D t u E e J i : ℕ} (hD : 0<D)
    (hsmooth : D ∣ 2^E*3^e) (hdepth : E+i≤J)
    (h₂ : C+D*t ≡ C+D*u [MOD 2^J]) (h₃ : C+D*t ≡ C+D*u [MOD 3^e]) :
    t ≡ u [MOD 2^i] := by
  have cop : (2^(E+i)).Coprime (3^e) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have mixed := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨h₂.of_dvd (pow_dvd_pow 2 hdepth),h₃⟩
  have hdiv : D*2^i ∣ 2^(E+i)*3^e := by
    rw [show 2^(E+i)*3^e = (2^E*3^e)*2^i by rw [pow_add]; ring]
    exact Nat.mul_dvd_mul_right hsmooth _
  exact Nat.ModEq.mul_left_cancel' hD.ne' (Nat.ModEq.add_left_cancel' C (mixed.of_dvd hdiv))

theorem cofactor_gap {C D t u E e J i : ℕ} (hD : 0<D)
    (hsmooth : D ∣ 2^E*3^e) (hdepth : E+i≤J)
    (h₂ : C+D*t ≡ C+D*u [MOD 2^J]) (h₃ : C+D*t ≡ C+D*u [MOD 3^e]) (htu : u<t) :
    2^i ≤ t-u := by
  have same := cofactors_same_prefix hD hsmooth hdepth h₂ h₃
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt htu) ((Nat.modEq_iff_dvd' htu.le).mp same.symm)

#print axioms cofactors_same_prefix
#print axioms cofactor_gap

end CollatzConjecture.FullHorizonOccupancy

/-! Binary precision for isolating a natural center when the exceptional
rewound rows have a uniform finite parent cutoff. All logarithms are base two. -/
namespace CollatzConjecture.FullHorizonOccupancy

/-- With a fixed exceptional-parent bound U, retain the alignment depth
and both necessary strict size bounds. -/
def nearOptimalDepth (E H c U : ℕ) : ℕ :=
  max (E+H) (max (c.log2+1) (U.log2+1))

theorem nearOptimalDepth_spec (E H c U : ℕ) :
    E+H ≤ nearOptimalDepth E H c U ∧
    c < 2^(nearOptimalDepth E H c U) ∧
    U < 2^(nearOptimalDepth E H c U) := by
  have lift (n : ℕ) (bound : n.log2+1 ≤ nearOptimalDepth E H c U) :
      n < 2^(nearOptimalDepth E H c U) :=
    (Nat.lt_log2_self (n:=n)).trans_le (Nat.pow_le_pow_right (by decide) bound)
  refine ⟨le_max_left _ _, lift c ?_, lift U ?_⟩ <;> unfold nearOptimalDepth <;> omega

private theorem binary_log_mono {x y : ℕ} (h : x≤y) : x.log2 ≤ y.log2 := by
  by_cases hx : x=0
  · simp [hx]
  have hy : y≠0 := by omega
  exact (Nat.le_log2 hy).mpr (((Nat.le_log2 hx).mp le_rfl).trans h)

/-- The explicit additive constant depends on the fixed table and the
exceptional-parent cutoff. The coefficient of log₂(c+1) is one. -/
theorem nearOptimalDepth_log_bound (E R A B U c : ℕ) :
    nearOptimalDepth E (max R ((A+B*c).log2+1)) c U ≤
      (c+1).log2 + max (E+R+(A+B+1).log2+2) (U.log2+1) := by
  have hH := source_horizon_log_bound R A B c
  have hc : c.log2 ≤ (c+1).log2 := binary_log_mono (Nat.le_succ c)
  unfold nearOptimalDepth
  omega

/-- The paper application may take U=C+D·3^R from the finite-live-source
bound on every exceptional rewound row. -/
theorem nearOptimalDepth_table_bound (E R A B C D c : ℕ) :
    let H := max R ((A+B*c).log2+1)
    let U := C+D*3^R
    let J := nearOptimalDepth E H c U
    E+H ≤ J ∧ c<2^J ∧ U<2^J ∧
      J ≤ (c+1).log2 + max (E+R+(A+B+1).log2+2) ((C+D*3^R).log2+1) := by
  dsimp only
  obtain ⟨h₁,h₂,h₃⟩ := nearOptimalDepth_spec E (max R ((A+B*c).log2+1)) c (C+D*3^R)
  exact ⟨h₁,h₂,h₃,nearOptimalDepth_log_bound ..⟩

#print axioms nearOptimalDepth_spec
#print axioms nearOptimalDepth_table_bound
end CollatzConjecture.FullHorizonOccupancy

/-! A witnessed strict drop at an original cofactor rules out every larger
cofactor with the same prefix. The single earlier cofactor need only have a
bounded contracting prefix. -/
namespace CollatzConjecture.FullHorizonOccupancy

open TriplingOneFamilySparseRequests

private theorem center_parameter {r : RequestRay} {t c E e J : ℕ}
    (hsmooth : r.parentStride ∣ 2^E*3^e) (hE : E ≤ J)
    (hbase : r.parentBase < r.parentStride)
    (h₂ : parent r t ≡ c [MOD 2^J]) (h₃ : parent r t ≡ c [MOD 3^e]) :
    ∃ u, parent r u=c := by
  have common := (Nat.modEq_and_modEq_iff_modEq_mul
    (((show Nat.Coprime 2 3 by decide).pow_left E).pow_right e)).mp
    ⟨h₂.of_dvd (pow_dvd_pow 2 hE),h₃⟩
  have modal := common.of_dvd hsmooth
  have row : parent r t ≡ r.parentBase [MOD r.parentStride] :=
    Nat.add_modulus_mul_modEq_iff.mpr .rfl
  have hres := row.symm.trans modal
  have hle : r.parentBase ≤ c := by
    change r.parentBase%r.parentStride = c%r.parentStride at hres
    rw [Nat.mod_eq_of_lt hbase] at hres
    rw [hres]
    exact Nat.mod_le _ _
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_exists_eq_add hle).1 hres
  exact ⟨u,hu.symm⟩

/-- All parents on this original ray in the specified mixed cylinder fail
their own full-horizon source test. The auxiliary rewind at parameter zero
can be excluded using either a parameter gap or an absolute parent bound. -/
theorem monotone_ray_exclusion (r : RequestRay) (c E e R H J : ℕ)
    (hD : 0<r.parentStride) (hB : 0<r.sourceStride)
    (hsmooth : r.parentStride ∣ 2^E*3^e)
    (hs : r.sourceStride ≤ r.sourceBase) (hp : r.parentStride ≤ r.parentBase)
    (hp2 : r.parentBase < 2*r.parentStride)
    (hrew : ∃ i ≤ R, shortcutSlope i (r.sourceBase-r.sourceStride)<2^i)
    (hmiss : ∀ u, parent r u=c → ¬Live (source r u))
    (hsize : ∀ u, parent r u=c → (source r u).log2+1 ≤ H)
    (hdepth : E+H ≤ J)
    (hrewDepth : E+(2*R+1) ≤ J ∨ (E+R ≤ J ∧ r.parentBase+r.parentStride*3^R < 2^J))
    (hcenter : c<2^J)
    (t : ℕ) (h₂ : parent r t ≡ c [MOD 2^J]) (h₃ : parent r t ≡ c [MOD 3^e]) :
    ¬Live (source r t) := by
  intro alive
  let r' := predecessorRay r
  have hp' : r'.parentBase < r'.parentStride := by dsimp [r',predecessorRay]; omega
  have orig : parent r' (t+1)=parent r t := predecessor_parent_succ r hp t
  have new₂ : parent r' (t+1) ≡ c [MOD 2^J] := orig ▸ h₂
  have new₃ : parent r' (t+1) ≡ c [MOD 3^e] := orig ▸ h₃
  obtain ⟨u,hu⟩ := center_parameter (r:=r') hsmooth (by omega : E ≤ J) hp' new₂ new₃
  have above : c ≤ parent r t := by
    change parent r t % 2^J = c % 2^J at h₂
    rw [Nat.mod_eq_of_lt hcenter] at h₂
    rw [← h₂]
    exact Nat.mod_le _ _
  cases u with
  | zero =>
    obtain ⟨i,hi,con⟩ := hrew
    have hiJ : E+i ≤ J := by rcases hrewDepth with hl|⟨hl,_⟩ <;> omega
    rw [← hu] at new₂ new₃
    have hco := cofactors_same_prefix (C:=r'.parentBase) (D:=r'.parentStride)
      (t:=t+1) (u:=0) hD hsmooth hiJ new₂ new₃
    have hsrc : source r' (t+1) ≡ source r' 0 [MOD 2^i] :=
      (hco.mul_left r'.sourceStride).add_left r'.sourceBase
    rw [predecessor_source_succ r hs] at hsrc
    have hcon : shortcutSlope i (source r t)<2^i := by
      rw [slope_eq_of_modEq hsrc]
      simpa [source,r',predecessorRay] using con
    have cap := (live_le_three_pow_of_contracting alive hcon).trans
      (Nat.pow_le_pow_right (by decide) hi)
    have ht0 : t ≤ r.sourceStride*t := by simpa using Nat.mul_le_mul_right t hB
    have ht1 : t+1 ≤ source r t := by
      unfold source
      omega
    rcases hrewDepth with gap | ⟨_,small⟩
    · have large := cofactor_gap (C:=r'.parentBase) (D:=r'.parentStride)
        (t:=t+1) (u:=0) hD hsmooth gap new₂ new₃ (by omega)
      have inc : 3^R < 2^(2*R+1) := by
        have weak : (3:ℕ)^R ≤ 4^R := Nat.pow_le_pow_left (by decide) _
        rw [pow_succ,pow_mul]
        change 3^R < 4^R*2
        have pos : 0<(4:ℕ)^R := by positivity
        omega
      omega
    · have hpSmall : parent r t < 2^J := (Nat.add_le_add_left
        (Nat.mul_le_mul_left r.parentStride (ht0.trans ((Nat.le_add_left _ _).trans cap))) _).trans_lt small
      have heq : parent r t=c := by
        change parent r t % 2^J = c % 2^J at h₂
        simpa only [Nat.mod_eq_of_lt hpSmall,Nat.mod_eq_of_lt hcenter] using h₂
      exact hmiss t heq alive
  | succ u =>
    have atCenter : parent r u=c := (predecessor_parent_succ r hp u).symm.trans hu
    have hut : u ≤ t := by
      by_contra! before
      have hlt : parent r t < parent r u := Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_left before hD) _
      omega
    have pos : 0<source r u := (hB.trans_le hs).trans_le (Nat.le_add_right _ _)
    have drops : ∃ i ≤ (source r u).log2+1, shortcutStep^[i] (source r u)<source r u := by
      by_contra! good
      exact hmiss u atCenter ⟨pos,good⟩
    obtain ⟨i,hi,drop⟩ := drops
    have hiH := hi.trans (hsize u atCenter)
    rw [← atCenter] at h₂ h₃
    have param := cofactors_same_prefix (C:=r.parentBase) (D:=r.parentStride) hD hsmooth
      (show E+i≤J by omega) h₂ h₃
    exact not_live_of_larger_modEq_drop (Nat.add_le_add_left (Nat.mul_le_mul_left r.sourceStride hut) _)
      ((param.mul_left r.sourceStride).add_left r.sourceBase) hi drop alive

end CollatzConjecture.FullHorizonOccupancy

/-! A computable bound on the amount of binary precision needed to certify a
negative original sparse-parent tariff test at an ordinary integer. -/
namespace CollatzConjecture.FullHorizonOccupancy

open Function TriplingOneFamilySparseRequests

private theorem no_drop_forces_request {rays : List RequestRay} (prof : FixedProfile rays)
    {r : RequestRay} (hr : r ∈ rays) {u : ℕ} (hl : Live (source r u)) :
    sparse Nat.size rays (parent r u) = true := by
  obtain ⟨_,hp,hb,hd⟩ := prof r hr
  rw [sparse_size_eq_log2]
  apply sparse_of_request hr hp _ ((live_iff_drops hl.1).1 hl)
  obtain ⟨a,ha⟩ := hd
  simp [parent,ha,Nat.add_mod,Nat.mul_assoc,hb]

private theorem fails_at_source {rays : List RequestRay} (prof : FixedProfile rays)
    {r : RequestRay} (hr : r ∈ rays) {u c : ℕ} (hu : parent r u = c)
    (hc : sparse Nat.size rays c = false) (hs : 0 < source r u) :
    ∃ i ≤ (source r u).log2+1, shortcutSlope i (source r u) < 2^i := by
  by_contra! no_contraction
  have live : Live (source r u) :=
    ⟨hs, fun i hi => prefix_no_drop (Nat.ModEq.refl _) (no_contraction i hi)⟩
  have hit := no_drop_forces_request prof hr live
  rw [hu,hc] at hit
  contradiction

/-- Every member of an affine table is bounded by the maximum of its field. -/
def fieldMax (field : RequestRay → ℕ) (rays : List RequestRay) : ℕ :=
  (rays.map field).foldr max 0

private theorem le_fieldMax (field : RequestRay → ℕ) {r : RequestRay} {rs : List RequestRay}
    (h : r ∈ rs) : field r ≤ fieldMax field rs := by
  induction rs with
  | nil => simp at h
  | cons s ss ih =>
    change field r ≤ max (field s) (fieldMax field ss)
    rcases List.mem_cons.mp h with he | he
    · subst r; exact le_max_left _ _
    · exact (ih he).trans (le_max_right _ _)

def sourceDepth (rays : List RequestRay) (R c : ℕ) : ℕ :=
  max R ((fieldMax RequestRay.sourceBase rays + fieldMax RequestRay.sourceStride rays * c).log2+1)

/-- For an outside parent, each compatible normalized cofactor already has a
contracting source prefix within the stated common bound. -/
private theorem contracts_at_outside {rs : List RequestRay} {c R : ℕ} (prof : FixedProfile rs)
    (base : ∀ r ∈ rs, 0 < r.sourceBase ∧ r.sourceStride ≤ r.sourceBase ∧
      r.parentStride ≤ r.parentBase)
    (rew : ∀ r ∈ rs, ∃ i ≤ R, shortcutSlope i (r.sourceBase-r.sourceStride) < 2^i)
    (hc : sparse Nat.size rs c = false) (r : RequestRay) (hr : r ∈ rs)
    (t : ℕ) (hit : parent (predecessorRay r) t = c) :
    ∃ i ≤ sourceDepth rs R c, shortcutSlope i (source (predecessorRay r) t) < 2^i := by
  obtain ⟨hpos, hs, hp⟩ := base r hr
  cases t with
  | zero =>
    obtain ⟨i,hw,hcon⟩ := rew r hr
    exact ⟨i, hw.trans (le_max_left _ _), by simpa [source,predecessorRay] using hcon⟩
  | succ t =>
    rw [predecessor_source_succ r hs t]
    rw [predecessor_parent_succ r hp t] at hit
    have srcpos : 0 < source r t := hpos.trans_le (Nat.le_add_right _ _)
    obtain ⟨i,hi,hcon⟩ := fails_at_source prof hr hit hc srcpos
    have hp' : 0 < r.parentStride := (prof r hr).2.1
    have htc : t ≤ c := by
      rw [←hit]
      exact (by simpa using Nat.mul_le_mul_right t hp' : t ≤ r.parentStride*t).trans
        (Nat.le_add_left _ _)
    have hsBound : source r t ≤ fieldMax RequestRay.sourceBase rs +
        fieldMax RequestRay.sourceStride rs * c := Nat.add_le_add
      (le_fieldMax _ hr) (Nat.mul_le_mul (le_fieldMax _ hr) htc)
    have hlog := (Nat.log2_lt srcpos.ne').2 (hsBound.trans_lt Nat.lt_log2_self)
    exact ⟨i,hi.trans ((Nat.add_le_add_right (Nat.le_of_lt_succ hlog) 1).trans
      (le_max_right _ _)),hcon⟩

/-- Precision sufficient to decide a negative full-horizon sparse test locally. -/
def exclusionDepth (rs : List RequestRay) (E R c : ℕ) : ℕ :=
  E + 2*sourceDepth rs R c +
      Nat.log2 (c+fieldMax RequestRay.parentBase rs+fieldMax RequestRay.parentStride rs+1)+2

/-- At this explicit depth the entire mixed cylinder of an outside parent
has the same negative sparse tariff test. -/
theorem outside_at_exclusionDepth (rs : List RequestRay) (E e R c : ℕ)
    (prof : FixedProfile rs) (bases : RewindBounds rs)
    (smooth : ∀ r∈rs, r.parentStride ∣ 2^E*3^e)
    (rew : ∀ r ∈ rs, ∃ i ≤ R, shortcutSlope i (r.sourceBase-r.sourceStride) < 2^i)
    (hc : sparse Nat.size rs c = false) {p : ℕ}
    (hd : p ≡ c [MOD 2^(exclusionDepth rs E R c)]) (ho : p ≡ c [MOD 3^e]) :
    sparse Nat.size rs p = false := by
  cases hnew : sparse Nat.size rs p with
  | false => rfl
  | true =>
    rw [sparse_size_eq_log2] at hnew
    obtain ⟨r,hr,t,hparent,hit,_,hdrop⟩ := sparse_iff.mp hnew
    obtain ⟨hs,hp,_,_⟩ := prof r hr
    obtain ⟨hsb,hpb,hp2⟩ := bases r hr
    have pos : 0 < r.sourceBase := hs.trans_le hsb
    have hl := (live_iff_drops (pos.trans_le (Nat.le_add_right _ _)) :
      Live (source r t) ↔ _).2 hdrop
    have base : ∀ v ∈ rs, 0<v.sourceBase ∧ v.sourceStride ≤ v.sourceBase ∧
        v.parentStride ≤ v.parentBase := by
      intro v hv
      obtain ⟨a,b,_⟩ := bases v hv
      exact ⟨(prof v hv).1.trans_le a,a,b⟩
    have hmiss : ∀ u, parent r u = c → ¬ Live (source r u) := by
      intro u hu alive
      have h := no_drop_forces_request prof hr alive
      rw [hu,hc] at h
      contradiction
    have spec := isolatingDepth_spec E (sourceDepth rs R c) c
      (fieldMax RequestRay.parentBase rs) (fieldMax RequestRay.parentStride rs)
    have hrange : r.parentBase+r.parentStride*3^(sourceDepth rs R c) <
        2^(exclusionDepth rs E R c) := lt_of_le_of_lt
      (Nat.add_le_add (le_fieldMax _ hr) (Nat.mul_le_mul_right _ (le_fieldMax _ hr))) spec.2.2
    exact False.elim ((original_ray_empty_neighborhood r c E e (sourceDepth rs R c)
      (exclusionDepth rs E R c) hp hs (smooth r hr) hsb hpb hp2
      (contracts_at_outside prof base rew hc r hr) hmiss spec.1 spec.2.1 hrange t
      (hit ▸ hd) (hit ▸ ho)) hl)

/-- For a fixed table and rewind bound the sufficient depth grows at most
linearly in the binary length of the physical parent. -/
theorem exclusionDepth_log_bound (rs : List RequestRay) (E R c : ℕ) :
    exclusionDepth rs E R c ≤ 3*(c+1).log2 +
      (E+2*(R+(fieldMax RequestRay.sourceBase rs+fieldMax RequestRay.sourceStride rs+1).log2+2)+
        (fieldMax RequestRay.parentBase rs+fieldMax RequestRay.parentStride rs+3).log2+3) :=
  isolatingDepth_log_bound _ _ _ _ _ _ _

/-- The finite rewind budget and the genuine-source bit-length constant
contribute through their maximum. -/
theorem exclusionDepth_log_bound_max (rs : List RequestRay) (E R c : ℕ) :
    exclusionDepth rs E R c ≤ 3*(c+1).log2 + E +
      2*max R ((fieldMax RequestRay.sourceBase rs+fieldMax RequestRay.sourceStride rs+1).log2+2)+
      (fieldMax RequestRay.parentBase rs+fieldMax RequestRay.parentStride rs+3).log2+3 := by
  let A := fieldMax RequestRay.sourceBase rs
  let B := fieldMax RequestRay.sourceStride rs
  let C := fieldMax RequestRay.parentBase rs
  let D := fieldMax RequestRay.parentStride rs
  have hs := source_horizon_log_bound 0 A B c
  have hp := source_horizon_log_bound 0 (C+D+1) 1 c
  simp only [Nat.zero_max,Nat.zero_add] at hs hp
  rw [one_mul,show C+D+1+c=c+C+D+1 by omega,
      show C+D+1+1+1=C+D+3 by omega] at hp
  change E+2*(max R ((A+B*c).log2+1))+(c+C+D+1).log2+2 ≤
    3*(c+1).log2+E+2*max R ((A+B+1).log2+2)+(C+D+3).log2+3
  omega

/-- An original descent propagates upwards in its fixed prefix class. A fixed
extra bound handles the finitely many earlier cofactors. -/
def monotoneDepth (rs : List RequestRay) (E R c : ℕ) : ℕ :=
  nearOptimalDepth E (sourceDepth rs R c) c
    (fieldMax RequestRay.parentBase rs + fieldMax RequestRay.parentStride rs * 3^R)

theorem outside_at_monotoneDepth (rs : List RequestRay) (E e R c : ℕ)
    (prof : FixedProfile rs) (bases : RewindBounds rs)
    (smooth : ∀ r∈rs, r.parentStride ∣ 2^E*3^e)
    (rew : ∀ r∈rs, ∃ i≤R, shortcutSlope i (r.sourceBase-r.sourceStride) < 2^i)
    (hc : sparse Nat.size rs c = false) {p : ℕ}
    (hd : p ≡ c [MOD 2^(monotoneDepth rs E R c)]) (ho : p ≡ c [MOD 3^e]) :
    sparse Nat.size rs p = false := by
  cases hnew : sparse Nat.size rs p with
  | false => rfl
  | true =>
    rw [sparse_size_eq_log2] at hnew
    obtain ⟨r,hr,t,_,hit,_,hdrop⟩ := sparse_iff.mp hnew
    obtain ⟨hs,hp,_,_⟩ := prof r hr
    obtain ⟨hsb,hpb,hp2⟩ := bases r hr
    have pos : 0 < r.sourceBase := hs.trans_le hsb
    have hl := (live_iff_drops (pos.trans_le (Nat.le_add_right _ _)) :
      Live (source r t) ↔ _).2 hdrop
    have hmiss : ∀ u, parent r u=c → ¬ Live (source r u) := by
      intro u hu live
      have h := no_drop_forces_request prof hr live
      rw [hu,hc] at h
      contradiction
    have hsize : ∀ u, parent r u=c → (source r u).log2+1 ≤ sourceDepth rs R c := by
      intro u hu
      have hu' : u ≤ c := by
        rw [←hu]
        exact (by simpa using Nat.mul_le_mul_right u hp : u ≤ r.parentStride*u).trans
          (Nat.le_add_left _ _)
      have hb : source r u ≤ fieldMax RequestRay.sourceBase rs+
          fieldMax RequestRay.sourceStride rs*c :=
        Nat.add_le_add (le_fieldMax _ hr) (Nat.mul_le_mul (le_fieldMax _ hr) hu')
      have hp' : 0 < source r u := pos.trans_le (Nat.le_add_right _ _)
      have hlog := (Nat.log2_lt hp'.ne').2 (hb.trans_lt Nat.lt_log2_self)
      exact (Nat.add_le_add_right (Nat.le_of_lt_succ hlog) 1).trans (le_max_right _ _)
    let U := fieldMax RequestRay.parentBase rs + fieldMax RequestRay.parentStride rs*3^R
    have spec := nearOptimalDepth_spec E (sourceDepth rs R c) c U
    have hR : R ≤ sourceDepth rs R c := le_max_left _ _
    have hrange : r.parentBase+r.parentStride*3^R < 2^(monotoneDepth rs E R c) :=
      lt_of_le_of_lt (Nat.add_le_add (le_fieldMax _ hr)
        (Nat.mul_le_mul_right _ (le_fieldMax _ hr))) spec.2.2
    exact False.elim ((monotone_ray_exclusion r c E e R (sourceDepth rs R c)
      (monotoneDepth rs E R c) hp hs (smooth r hr) hsb hpb hp2 (rew r hr) hmiss hsize
      spec.1 (Or.inr ⟨(Nat.add_le_add_left hR E).trans spec.1,hrange⟩) spec.2.1 t
      (hit ▸ hd) (hit ▸ ho)) hl)

theorem monotoneDepth_log_bound (rs : List RequestRay) (E R c : ℕ) :
    monotoneDepth rs E R c ≤ (c+1).log2 + max
      (E+R+(fieldMax RequestRay.sourceBase rs+fieldMax RequestRay.sourceStride rs+1).log2+2)
      ((fieldMax RequestRay.parentBase rs + fieldMax RequestRay.parentStride rs*3^R).log2+1) :=
  nearOptimalDepth_log_bound _ _ _ _ _ _

#print axioms outside_at_monotoneDepth
#print axioms monotoneDepth_log_bound

#print axioms outside_at_exclusionDepth
#print axioms exclusionDepth_log_bound

end CollatzConjecture.FullHorizonOccupancy

/-! Simultaneous original sparse tariffs for a finite list of affine helper
parents on a common incoming cofactor. -/
namespace CollatzConjecture.FullHorizonOccupancy
open TriplingOneFamilySparseRequests

/-- A helper is represented by its ordinary parent intercept and stride. -/
def helperValue (h : ℕ × ℕ) (t : ℕ) : ℕ := h.1 + h.2*t

/-- A common binary depth for the entire helper pool. This also covers empty
pools and constant helpers. -/
def helperDepth (rs : List RequestRay) (E R : ℕ) (helpers : List (ℕ × ℕ)) (t₀ : ℕ) : ℕ :=
  (helpers.map (fun h => monotoneDepth rs E R (helperValue h t₀))).foldr max 0

private theorem le_helperDepth (rs : List RequestRay) (E R t₀ : ℕ)
    (helpers : List (ℕ × ℕ)) {h : ℕ × ℕ} (hm : h∈helpers) :
    monotoneDepth rs E R (helperValue h t₀) ≤ helperDepth rs E R helpers t₀ := by
  induction helpers with
  | nil => simp at hm
  | cons h' rest ih =>
    change _ ≤ max _ (helperDepth rs E R rest t₀)
    rcases List.mem_cons.mp hm with rfl | mem
    · exact Nat.le_max_left _ _
    · exact (ih mem).trans (Nat.le_max_right _ _)

/-- Physical helper prices and incoming requests share this parameter cell. -/
def ParameterCell (J e t t₀ : ℕ) : Prop := t ≡ t₀ [MOD 2^J] ∧ t ≡ t₀ [MOD 3^e]

private theorem parameterCell_iff (J e t t₀ : ℕ) :
    ParameterCell J e t t₀ ↔ t ≡ t₀ [MOD 2^J*3^e] :=
  Nat.modEq_and_modEq_iff_modEq_mul (((by decide : Nat.Coprime 2 3).pow_left J).pow_right e)

/-- Every original helper has the high price on this one common parameter cell. -/
theorem simultaneous_outside (rs : List RequestRay) (E e R t₀ : ℕ)
    (helpers : List (ℕ × ℕ)) (prof : FixedProfile rs) (bases : RewindBounds rs)
    (smooth : ∀ r∈rs, r.parentStride ∣ 2^E*3^e)
    (rew : ∀ r∈rs, ∃ i≤R, shortcutSlope i (r.sourceBase-r.sourceStride)<2^i)
    (outside : ∀ h∈helpers, sparse Nat.size rs (helperValue h t₀)=false)
    {t : ℕ} (cell : ParameterCell (helperDepth rs E R helpers t₀) e t t₀) :
    ∀ h∈helpers, sparse Nat.size rs (helperValue h t)=false := by
  intro h mem
  have less := le_helperDepth rs E R t₀ helpers mem
  apply outside_at_monotoneDepth rs E e R (helperValue h t₀) prof bases smooth rew (outside h mem)
  · exact ((cell.1.of_dvd (pow_dvd_pow 2 less)).mul_left h.2).add_left h.1
  · exact (cell.2.mul_left h.2).add_left h.1

/-- The incoming arithmetic ray meets the specified common parameter cell at
arbitrarily large full-horizon survivors exactly when its fixed prefixes pass. -/
theorem incoming_parameter_cell_iff (r : RequestRay) (J e t₀ : ℕ) (hs : 0<r.sourceStride) :
    (∀ K, ∃ t, K<t ∧ ParameterCell J e t t₀ ∧ Live (source r t)) ↔
    ∀ i≤(r.sourceStride*(2^J*3^e)).factorization 2, 2^i ≤ shortcutSlope i (source r t₀) := by
  let m := 2^J*3^e
  let q := r.sourceStride*m
  have hm : 0 < m := by dsimp [m]; positivity
  have hq : 0<q := Nat.mul_pos hs hm
  rw [←progression_iff (source r t₀) _ hq]
  constructor
  · intro h K
    obtain ⟨t,large,cell,alive⟩ := h K
    have le : t≤r.sourceStride*t := by simpa using Nat.mul_le_mul_right t hs
    have eq := (parameterCell_iff J e t t₀).1 cell
    refine ⟨_,large.trans_le (le.trans (Nat.le_add_left _ _)),?_,alive⟩
    exact (eq.mul_left' r.sourceStride).add_left r.sourceBase
  · intro h K
    obtain ⟨n,large,congr,alive⟩ := h (max (source r K) (source r t₀))
    obtain ⟨u,hu⟩ := (Nat.modEq_iff_exists_eq_add (by omega : source r t₀≤n)).1 congr.symm
    let t := t₀+m*u
    have eq : n=source r t := by
      rw [hu]
      dsimp [source,t,q]
      ring
    have lt : K<t := by
      by_contra! sm
      have le : source r t ≤ source r K := Nat.add_le_add_left (Nat.mul_le_mul_left _ sm) _
      omega
    exact ⟨t,lt,(parameterCell_iff J e t t₀).2 (Nat.add_modulus_mul_modEq_iff.mpr .rfl),eq ▸ alive⟩

/-- The physical high tariff uses the original K=196609, so 9K=1769481. -/
theorem high_tariff {rs : List RequestRay} {c : ℕ} (h : sparse Nat.size rs c=false) :
    rank Nat.size rs 196609 c = 1769481*c := by simp [rank,h]

/-- Joint cofinal witnesses: one actual incoming original sparse parent B and
all the high-priced helpers come from exactly the same parameter t. -/
theorem cofinal_actual_parents_high_helpers (rs : List RequestRay) (E e R t₀ : ℕ)
    (helpers : List (ℕ × ℕ)) (prof : FixedProfile rs) (bases : RewindBounds rs)
    (smooth : ∀ r∈rs, r.parentStride ∣ 2^E*3^e)
    (rew : ∀ r∈rs, ∃ i≤R, shortcutSlope i (r.sourceBase-r.sourceStride)<2^i)
    (outside : ∀ h∈helpers, sparse Nat.size rs (helperValue h t₀)=false)
    {r : RequestRay} (mem : r∈rs)
    (test : ∀ i≤(r.sourceStride*(2^(helperDepth rs E R helpers t₀)*3^e)).factorization 2,
      2^i ≤ shortcutSlope i (source r t₀)) :
    ∀ K, ∃ t, K<parent r t ∧ ParameterCell (helperDepth rs E R helpers t₀) e t t₀ ∧
      Live (source r t) ∧ sparse Nat.size rs (parent r t)=true ∧
      rank Nat.size rs 196609 (parent r t) = parent r t ∧
      ∀ h∈helpers, sparse Nat.size rs (helperValue h t)=false ∧
        rank Nat.size rs 196609 (helperValue h t) = 1769481 * helperValue h t := by
  intro K
  obtain ⟨hs,hp,hb,hd⟩ := prof r mem
  obtain ⟨t,large,cell,alive⟩ := (incoming_parameter_cell_iff r _ e t₀ hs).2 test K
  have le : t ≤ r.parentStride*t := by simpa using Nat.mul_le_mul_right t hp
  have request : sparse Nat.size rs (parent r t)=true := by
    rw [sparse_size_eq_log2]
    apply sparse_of_request mem hp _ ((live_iff_drops alive.1).1 alive)
    obtain ⟨a,ha⟩ := hd
    simp [parent,ha,Nat.mul_assoc,Nat.add_mod,hb]
  refine ⟨t,large.trans_le (le.trans (Nat.le_add_left _ _)),cell,alive,request,
    rank_at_sparse request,fun h hm => ?_⟩
  have off := simultaneous_outside rs E e R t₀ helpers prof bases smooth rew outside cell h hm
  exact ⟨off,high_tariff off⟩

/-- For an actual incoming parent, a numerically smaller outside-S helper
satisfies the strict rank budget precisely below the scaled budget. -/
theorem outside_helper_fits_iff (rs : List RequestRay) {B c : ℕ}
    (incoming : sparse Nat.size rs B=true) (off : sparse Nat.size rs c=false) :
    rank Nat.size rs 196609 c < rank Nat.size rs 196609 B ↔ 1769481*c<B := by
  rw [rank_at_sparse incoming,high_tariff off]

/-- Each eligible branch in a specified family must use a helper from the
finite outside pool in the band c < B ≤ 1769481*c. None of those branches
satisfies the original strict rank comparison at B. Other branches and their
prices are unconstrained. -/
theorem mandatory_pool_not_affordable {α : Type*} (rs : List RequestRay) (B t : ℕ)
    (helpers : List (ℕ × ℕ)) (eligible : α → Prop) (requires : α → ℕ → Prop)
    (incoming : sparse Nat.size rs B=true)
    (off : ∀ h∈helpers, sparse Nat.size rs (helperValue h t)=false)
    (mandatory : ∀ a, eligible a → ∃ h∈helpers, requires a (helperValue h t) ∧
      helperValue h t < B ∧ B ≤ 1769481*helperValue h t) :
    ¬∃ a, eligible a ∧ ∀ c, requires a c →
      rank Nat.size rs 196609 c < rank Nat.size rs 196609 B := by
  rintro ⟨a,ok,budget⟩
  obtain ⟨h,mem,uses,_,cost⟩ := mandatory a ok
  exact (Nat.not_lt_of_ge cost) ((outside_helper_fits_iff rs incoming (off h mem)).1
    (budget _ uses))

#print axioms simultaneous_outside
#print axioms incoming_parameter_cell_iff
#print axioms cofinal_actual_parents_high_helpers
#print axioms mandatory_pool_not_affordable
end CollatzConjecture.FullHorizonOccupancy

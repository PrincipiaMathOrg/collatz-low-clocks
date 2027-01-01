import Mathlib
import Collatz.Community.Ledger.AffineOddCount
import Collatz.Community.Ledger.CylinderBlockMoments

/-!
# Survivor cylinders: complete progressions, the floor count, and the free-step recursion

sk-equi §2–4 (critic-102 CONFIRMED). `T = shortcutStep`, `o_t(r) = oddCount t r`,
`O t = clog 3 (2^t)` (least `o` with `2^t ≤ 3^o`).
`A K = {r < 2^K : O t ≤ o_t(r) for all t ≤ K}` (Terras-admissible residues, `3^{o_t} ≥ 2^t`),
`Floor K = {r ∈ A K : o_K(r) = O K}`.

**Part 1 (complete progressions mod q).** For a progression `s + d u`, `u < N`, with `d` a unit
mod `q`, the class counts `c_x` satisfy `∑_x |q c_x − N| = 2 ℓ (q − ℓ)`, `ℓ = N mod q`
(`prog_dev`). For a disjoint union of such progressions the deviations add up to at most the sum
(`union_dev`); in total variation, `tv ≤ ∑ ℓ_i(q−ℓ_i)/(q |S|) ≤ (q/4)·#APs/|S|` (`union_tv_le`).
With equal lengths `2^L`, steps powers of two and `q` odd: `tv ≤ ℓ(q−ℓ)/(q 2^L)` (`pow_two_tv_le`;
sk-equi Theorem A).

**Part 2 (top-bit recursion, sk-equi §4).** `A (K+1) ⊆ lifts K := {r < 2^{K+1} : r mod 2^K ∈ A K}`
always (`A_succ_subset`), with equality at a free `K` (`O (K+1) = O K`, `A_succ_of_free`). Hence
`f_{K+1}(ζ) = (1 + ζ^{2^K}) f_K(ζ) − ∑_{x ∈ D} ζ^x` in every commutative ring, with `D` the killed
lifts (`f_succ`), `D = ∅` at free `K`, so `f_{K+1} = (1 + ζ^{2^K}) f_K` and `|A (K+1)| = 2|A K|`
(`f_succ_of_free`, `card_succ_of_free`).

**Part 3 (Lemma 3.1 + Theorem B).** `depth K r` = first `t` with `O K ≤ o_t(r)`. For `r ∈ A K`
the whole progression `r mod 2^k + 2^k u`, `u < 2^{K−k}` lies in `A K` and has the same depth
(`cyl_mem`); it contains exactly one floor element (`floor_count`). The cylinders partition `A K`
(`A_eq_biUnion`, `cyl_disjoint`) and their number is `|Floor K|` (`card_cylinders`).
Consequently, for odd `q`, `2 ∑_x |q c_x − |A K|| ≤ q² |Floor K|` and
`tv(A K mod q) ≤ q |Floor K| / (4 |A K|)` (`tv_A_le`; sk-equi Theorem B).
-/

namespace CollatzConjecture.SurvivorCylinders

open Finset Function CollatzConjecture.SignedPrefixGate Classical

/-! ## Part 1: complete progressions mod q -/

/-- Number of elements of `S` in the residue class `c` mod `q`. -/
noncomputable def classCount (q : ℕ) (S : Finset ℕ) (c : ZMod q) : ℕ :=
  #(S.filter fun n : ℕ => (n : ZMod q) = c)

/-- The progression `{s + d u : u < N}`. -/
noncomputable def prog (s d N : ℕ) : Finset ℕ := (range N).image fun u => s + d * u

/-- Total-variation distance of `S mod q` from uniform on `ZMod q`. -/
noncomputable def tv (q : ℕ) [NeZero q] (S : Finset ℕ) : ℝ :=
  (∑ c : ZMod q, |(classCount q S c : ℝ) / #S - 1 / q|) / 2

theorem card_prog (s d N : ℕ) (hd : 0 < d) : #(prog s d N) = N := by
  unfold prog
  rw [card_image_of_injective _ (fun a b h =>
    Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)), card_range]

theorem card_filter_cast_eq (q N : ℕ) [NeZero q] (c : ZMod q) :
    #((range N).filter fun u : ℕ => (u : ZMod q) = c) = N / q + if c.val < N % q then 1 else 0 := by
  have h := Nat.count_modEq_card (b := N) (Nat.pos_of_neZero q) c.val
  rw [Nat.count_eq_card_filter_range, Nat.mod_eq_of_lt (ZMod.val_lt c)] at h
  rw [← h]
  congr 1
  refine filter_congr fun u _ => ?_
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

theorem sum_zmod_val {M : Type*} [AddCommMonoid M] (q : ℕ) [NeZero q] (g : ℕ → M) :
    ∑ c : ZMod q, g c.val = ∑ i ∈ range q, g i := by
  refine sum_nbij' (fun c => c.val) (fun i => (i : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro c _; simpa using ZMod.val_lt c
  · intro i _; simp
  · intro c _; simp
  · intro i hi; exact ZMod.val_natCast_of_lt (by simpa using hi)
  · intro c _; rfl

theorem sum_range_dev (q ℓ : ℕ) (h : ℓ ≤ q) :
    ∑ i ∈ range q, |(q : ℤ) * (if i < ℓ then 1 else 0) - ℓ| = 2 * ℓ * ((q : ℤ) - ℓ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add]
  have h1 : ∑ i ∈ range ℓ, |((ℓ + m : ℕ) : ℤ) * (if i < ℓ then 1 else 0) - ℓ| =
      ∑ _i ∈ range ℓ, (m : ℤ) := by
    refine sum_congr rfl fun i hi => ?_
    rw [if_pos (mem_range.mp hi)]; push_cast; rw [mul_one, add_sub_cancel_left]
    exact abs_of_nonneg (by positivity)
  have h2 : ∑ j ∈ range m, |((ℓ + m : ℕ) : ℤ) * (if ℓ + j < ℓ then 1 else 0) - ℓ| =
      ∑ _j ∈ range m, (ℓ : ℤ) := by
    refine sum_congr rfl fun j _ => ?_
    rw [if_neg (by omega), mul_zero, zero_sub, abs_neg]
    exact abs_of_nonneg (by positivity)
  rw [h1, h2, sum_const, sum_const, card_range, card_range]
  push_cast
  simp only [nsmul_eq_mul]
  ring

theorem classCount_prog (q : ℕ) (s d N : ℕ) (hd : 0 < d) (hu : IsUnit (d : ZMod q))
    (c : ZMod q) :
    classCount q (prog s d N) c =
      #((range N).filter fun u : ℕ => (u : ZMod q) = ↑hu.unit⁻¹ * (c - s)) := by
  unfold classCount prog
  rw [filter_image, card_image_of_injective _ (fun a b h =>
    Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h))]
  congr 1
  refine filter_congr fun u _ => ?_
  rw [Units.eq_inv_mul_iff_mul_eq, IsUnit.unit_spec]
  push_cast
  constructor
  · intro h; rw [← h]; ring
  · intro h; rw [h]; ring

/-- One complete progression: `∑_x |q c_x − N| = 2 ℓ (q − ℓ)` with `ℓ = N mod q`. -/
theorem prog_dev (q : ℕ) [NeZero q] (s d N : ℕ) (hd : 0 < d) (hu : IsUnit (d : ZMod q)) :
    ∑ c : ZMod q, |(q : ℤ) * classCount q (prog s d N) c - N| =
      2 * ((N % q : ℕ) : ℤ) * ((q : ℤ) - (N % q : ℕ)) := by
  simp_rw [classCount_prog q s d N hd hu]
  let e : ZMod q ≃ ZMod q :=
    (Equiv.subRight (s : ZMod q)).trans (Units.mulLeft hu.unit⁻¹)
  have he : ∀ c, e c = ↑hu.unit⁻¹ * (c - s) := fun c => rfl
  rw [← Equiv.sum_comp e.symm]
  simp_rw [← he, Equiv.apply_symm_apply]
  simp_rw [card_filter_cast_eq q N]
  rw [sum_zmod_val q (fun i => |(q : ℤ) * ((N / q + if i < N % q then 1 else 0 : ℕ) : ℤ) - N|),
    ← sum_range_dev q (N % q) (Nat.mod_lt _ (Nat.pos_of_neZero q)).le]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have hN : (N : ℤ) = q * (N / q : ℕ) + (N % q : ℕ) := by exact_mod_cast (Nat.div_add_mod N q).symm
  rw [hN]
  push_cast
  split_ifs <;> ring

/-- A disjoint union of complete progressions: the class-count deviations add. -/
theorem union_dev {ι : Type*} (q : ℕ) [NeZero q] (I : Finset ι) (s d N : ι → ℕ)
    (hd : ∀ i ∈ I, 0 < d i) (hu : ∀ i ∈ I, IsUnit (d i : ZMod q))
    (hdisj : (I : Set ι).PairwiseDisjoint fun i => prog (s i) (d i) (N i)) :
    ∑ c : ZMod q, |(q : ℤ) * classCount q (I.biUnion fun i => prog (s i) (d i) (N i)) c -
        #(I.biUnion fun i => prog (s i) (d i) (N i))| ≤
      ∑ i ∈ I, 2 * ((N i % q : ℕ) : ℤ) * ((q : ℤ) - (N i % q : ℕ)) := by
  have hcard : #(I.biUnion fun i => prog (s i) (d i) (N i)) = ∑ i ∈ I, N i := by
    rw [card_biUnion hdisj]; exact sum_congr rfl fun i hi => card_prog _ _ _ (hd i hi)
  have hcc : ∀ c : ZMod q, classCount q (I.biUnion fun i => prog (s i) (d i) (N i)) c =
      ∑ i ∈ I, classCount q (prog (s i) (d i) (N i)) c := by
    intro c
    unfold classCount
    rw [filter_biUnion, card_biUnion]
    intro i hi j hj hij
    exact disjoint_filter_filter (hdisj hi hj hij)
  calc ∑ c : ZMod q, |(q : ℤ) * classCount q (I.biUnion fun i => prog (s i) (d i) (N i)) c -
        #(I.biUnion fun i => prog (s i) (d i) (N i))|
      = ∑ c : ZMod q, |∑ i ∈ I, ((q : ℤ) * classCount q (prog (s i) (d i) (N i)) c - N i)| := by
        refine sum_congr rfl fun c _ => ?_
        rw [hcc, hcard, sum_sub_distrib]; push_cast; rw [mul_sum]
    _ ≤ ∑ c : ZMod q, ∑ i ∈ I, |(q : ℤ) * classCount q (prog (s i) (d i) (N i)) c - N i| :=
        sum_le_sum fun c _ => abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ I, ∑ c : ZMod q, |(q : ℤ) * classCount q (prog (s i) (d i) (N i)) c - N i| :=
        sum_comm
    _ = _ := sum_congr rfl fun i hi => prog_dev q _ _ _ (hd i hi) (hu i hi)

theorem four_mul_le (q ℓ : ℕ) : 4 * (2 * (ℓ : ℤ) * ((q : ℤ) - ℓ)) ≤ 2 * (q : ℤ) ^ 2 := by
  nlinarith [sq_nonneg ((q : ℤ) - 2 * ℓ)]

theorem tv_eq (q : ℕ) [NeZero q] (S : Finset ℕ) (hS : 0 < #S) :
    tv q S = ((∑ c : ZMod q, |(q : ℤ) * classCount q S c - #S| : ℤ) : ℝ) / (2 * q * #S) := by
  unfold tv
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hS' : (0 : ℝ) < #S := by exact_mod_cast hS
  push_cast
  rw [show (2 * (q : ℝ) * #S) = (q * #S) * 2 by ring, ← div_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show (classCount q S c : ℝ) / #S - 1 / q = ((q : ℝ) * classCount q S c - #S) / (q * #S) by
    field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * #S)]

/-- TV of a disjoint union of complete progressions with unit steps. -/
theorem union_tv_le {ι : Type*} (q : ℕ) [NeZero q] (I : Finset ι) (s d N : ι → ℕ)
    (hd : ∀ i ∈ I, 0 < d i) (hu : ∀ i ∈ I, IsUnit (d i : ZMod q))
    (hdisj : (I : Set ι).PairwiseDisjoint fun i => prog (s i) (d i) (N i))
    (hS : 0 < #(I.biUnion fun i => prog (s i) (d i) (N i))) :
    tv q (I.biUnion fun i => prog (s i) (d i) (N i)) ≤
      (∑ i ∈ I, ((N i % q : ℕ) : ℝ) * ((q : ℝ) - (N i % q : ℕ))) /
        (q * #(I.biUnion fun i => prog (s i) (d i) (N i))) := by
  rw [tv_eq q _ hS]
  have h := union_dev q I s d N hd hu hdisj
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hS' : (0 : ℝ) < #(I.biUnion fun i => prog (s i) (d i) (N i)) := by exact_mod_cast hS
  have h' := (Int.cast_le (R := ℝ)).mpr h
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_abs] at h' ⊢
  have e : ∑ i ∈ I, 2 * ((N i % q : ℕ) : ℝ) * ((q : ℝ) - (N i % q : ℕ)) =
      2 * ∑ i ∈ I, ((N i % q : ℕ) : ℝ) * ((q : ℝ) - (N i % q : ℕ)) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e] at h'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h' (le_of_lt (mul_pos hq hS'))]

/-- The universal form: `tv ≤ (q/4) · #APs / |S|`. -/
theorem union_tv_le_card {ι : Type*} (q : ℕ) [NeZero q] (I : Finset ι) (s d N : ι → ℕ)
    (hd : ∀ i ∈ I, 0 < d i) (hu : ∀ i ∈ I, IsUnit (d i : ZMod q))
    (hdisj : (I : Set ι).PairwiseDisjoint fun i => prog (s i) (d i) (N i))
    (hS : 0 < #(I.biUnion fun i => prog (s i) (d i) (N i))) :
    tv q (I.biUnion fun i => prog (s i) (d i) (N i)) ≤
      q * #I / (4 * #(I.biUnion fun i => prog (s i) (d i) (N i))) := by
  refine (union_tv_le q I s d N hd hu hdisj hS).trans ?_
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hS' : (0 : ℝ) < #(I.biUnion fun i => prog (s i) (d i) (N i)) := by exact_mod_cast hS
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsum : ∑ i ∈ I, ((N i % q : ℕ) : ℝ) * ((q : ℝ) - (N i % q : ℕ)) ≤
      ∑ _i ∈ I, (q : ℝ) ^ 2 / 4 :=
    sum_le_sum fun i _ => by nlinarith [sq_nonneg ((q : ℝ) - 2 * (N i % q : ℕ))]
  rw [sum_const, nsmul_eq_mul] at hsum
  have := mul_le_mul_of_nonneg_right hsum
    (by positivity : (0 : ℝ) ≤ 4 * #(I.biUnion fun i => prog (s i) (d i) (N i)))
  nlinarith

theorem isUnit_two_pow (q k : ℕ) (hq : Odd q) : IsUnit ((2 ^ k : ℕ) : ZMod q) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hq))

/-- sk-equi Theorem A, general form: `c` disjoint complete progressions of length `2^L` with
power-of-two steps, `q` odd: `∑_x |q c_x − |S|| ≤ 2 c ℓ (q − ℓ)` and
`tv ≤ ℓ (q − ℓ) / (q 2^L)`, `ℓ = 2^L mod q`. -/
theorem pow_two_dev_le {ι : Type*} (q : ℕ) [NeZero q] (hq : Odd q) (I : Finset ι) (s k : ι → ℕ)
    (L : ℕ) (hdisj : (I : Set ι).PairwiseDisjoint fun i => prog (s i) (2 ^ k i) (2 ^ L)) :
    ∑ c : ZMod q, |(q : ℤ) * classCount q (I.biUnion fun i => prog (s i) (2 ^ k i) (2 ^ L)) c -
        #(I.biUnion fun i => prog (s i) (2 ^ k i) (2 ^ L))| ≤
      #I * (2 * ((2 ^ L % q : ℕ) : ℤ) * ((q : ℤ) - (2 ^ L % q : ℕ))) := by
  have h := union_dev q I s (fun i => 2 ^ k i) (fun _ => 2 ^ L) (fun i _ => by positivity)
    (fun i _ => isUnit_two_pow q (k i) hq) hdisj
  rw [sum_const, nsmul_eq_mul] at h
  exact h

theorem pow_two_tv_le {ι : Type*} (q : ℕ) [NeZero q] (hq : Odd q) (I : Finset ι) (s k : ι → ℕ)
    (L : ℕ) (hdisj : (I : Set ι).PairwiseDisjoint fun i => prog (s i) (2 ^ k i) (2 ^ L))
    (hI : I.Nonempty) :
    tv q (I.biUnion fun i => prog (s i) (2 ^ k i) (2 ^ L)) ≤
      ((2 ^ L % q : ℕ) : ℝ) * ((q : ℝ) - (2 ^ L % q : ℕ)) / (q * 2 ^ L) := by
  have hcard : #(I.biUnion fun i => prog (s i) (2 ^ k i) (2 ^ L)) = #I * 2 ^ L := by
    rw [card_biUnion hdisj, sum_congr rfl fun i _ => card_prog _ _ _ (by positivity), sum_const,
      smul_eq_mul]
  have hI' : 0 < #I := hI.card_pos
  have hS : 0 < #(I.biUnion fun i => prog (s i) (2 ^ k i) (2 ^ L)) := by
    rw [hcard]; positivity
  have h := union_tv_le q I s (fun i => 2 ^ k i) (fun _ => 2 ^ L) (fun i _ => by positivity)
    (fun i _ => isUnit_two_pow q (k i) hq) hdisj hS
  rw [sum_const, nsmul_eq_mul, hcard] at h
  refine h.trans (le_of_eq ?_)
  have : (0 : ℝ) < #I := by exact_mod_cast hI'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  push_cast
  field_simp

/-! ## Part 2: Terras-admissible residues and the top-bit recursion -/

/-- `O t = ⌈t log₃ 2⌉`, the least `o` with `2^t ≤ 3^o`. -/
noncomputable def O (t : ℕ) : ℕ := Nat.clog 3 (2 ^ t)

theorem O_le_iff (t o : ℕ) : O t ≤ o ↔ 2 ^ t ≤ 3 ^ o :=
  Nat.clog_le_iff_le_pow (by norm_num)

theorem O_mono {t t' : ℕ} (h : t ≤ t') : O t ≤ O t' :=
  Nat.clog_mono_right 3 (Nat.pow_le_pow_right (by norm_num) h)

/-- `r` is admissible for `K` steps: `3^{o_t(r)} ≥ 2^t` for every `t ≤ K`. -/
def Adm (K r : ℕ) : Prop := ∀ t ≤ K, O t ≤ oddCount t r

/-- The admissible residues mod `2^K`. -/
noncomputable def A (K : ℕ) : Finset ℕ := (range (2 ^ K)).filter (Adm K)

/-- Floor elements: admissible with `o_K = O K`. -/
noncomputable def Floor (K : ℕ) : Finset ℕ := (A K).filter fun r => oddCount K r = O K

theorem mem_A {K r : ℕ} : r ∈ A K ↔ r < 2 ^ K ∧ Adm K r := by
  unfold A; rw [mem_filter, mem_range]

theorem oc_zero (r : ℕ) : oddCount 0 r = 0 := by
  have := oddCount_le 0 r; omega

theorem oc_add : ∀ a b r : ℕ,
    oddCount (a + b) r = oddCount a r + oddCount b (shortcutStep^[a] r)
  | 0, b, r => by rw [oc_zero, zero_add, zero_add, iterate_zero_apply]
  | a + 1, b, r => by
    rw [show a + 1 + b = (a + b) + 1 by omega, CylinderBlockMoments.oc_succ, oc_add a b,
      CylinderBlockMoments.oc_succ, iterate_succ_apply]
    ring

theorem oc_mono {t t' : ℕ} (h : t ≤ t') (r : ℕ) : oddCount t r ≤ oddCount t' r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [oc_add]; omega

theorem oc_succ_le (t r : ℕ) : oddCount (t + 1) r ≤ oddCount t r + 1 := by
  rw [oc_add t 1]; have := oddCount_le 1 (shortcutStep^[t] r); omega

theorem oc_shift : ∀ t r w : ℕ, oddCount t (r + 2 ^ t * w) = oddCount t r
  | 0, r, w => by rw [oc_zero, oc_zero]
  | t + 1, r, w => by
    rw [CylinderBlockMoments.oc_succ, CylinderBlockMoments.oc_succ,
      show 2 ^ (t + 1) * w = 2 * (2 ^ t * w) by ring, CylinderBlockMoments.step_affine,
      show 3 ^ (r % 2) * (2 ^ t * w) = 2 ^ t * (3 ^ (r % 2) * w) by ring, oc_shift t]
    omega

theorem oc_mod (t r : ℕ) : oddCount t r = oddCount t (r % 2 ^ t) := by
  conv_lhs => rw [← Nat.mod_add_div r (2 ^ t)]
  exact oc_shift t _ _

/-- `o_t` depends only on `r mod 2^k` for `t ≤ k`. -/
theorem oc_congr {t k r r' : ℕ} (h : t ≤ k) (hr : r % 2 ^ k = r' % 2 ^ k) :
    oddCount t r = oddCount t r' := by
  have hd : 2 ^ t ∣ 2 ^ k := pow_dvd_pow 2 h
  rw [oc_mod t r, oc_mod t r', ← Nat.mod_mod_of_dvd r hd, ← Nat.mod_mod_of_dvd r' hd, hr]

/-- The lifts of `A K` to `2^{K+1}`. -/
noncomputable def lifts (K : ℕ) : Finset ℕ := (range (2 ^ (K + 1))).filter fun r => r % 2 ^ K ∈ A K

/-- The killed lifts (residues whose coefficient stopping time is exactly `K + 1`). -/
noncomputable def killed (K : ℕ) : Finset ℕ := lifts K \ A (K + 1)

theorem A_succ_subset (K : ℕ) : A (K + 1) ⊆ lifts K := by
  intro r hr
  rw [mem_A] at hr
  unfold lifts
  rw [mem_filter, mem_range, mem_A]
  refine ⟨hr.1, Nat.mod_lt _ (by positivity), fun t ht => ?_⟩
  rw [← oc_congr ht (Nat.mod_mod _ _).symm]
  exact hr.2 t (by omega)

/-- At a free `K` (`O (K+1) = O K`) both lifts survive. -/
theorem A_succ_of_free {K : ℕ} (hK : O (K + 1) = O K) : A (K + 1) = lifts K := by
  refine (A_succ_subset K).antisymm fun r hr => ?_
  unfold lifts at hr
  rw [mem_filter, mem_range, mem_A] at hr
  rw [mem_A]
  refine ⟨hr.1, fun t ht => ?_⟩
  rcases Nat.lt_or_ge t (K + 1) with h | h
  · rw [oc_congr (by omega : t ≤ K) (Nat.mod_mod _ _).symm]
    exact hr.2.2 t (by omega)
  · have ht' : t = K + 1 := by omega
    subst ht'
    rw [hK]
    calc O K ≤ oddCount K (r % 2 ^ K) := hr.2.2 K le_rfl
      _ = oddCount K r := oc_congr le_rfl (Nat.mod_mod _ _)
      _ ≤ oddCount (K + 1) r := oc_mono (by omega) r

theorem killed_of_free {K : ℕ} (hK : O (K + 1) = O K) : killed K = ∅ := by
  unfold killed; rw [A_succ_of_free hK, sdiff_self, bot_eq_empty]

theorem A_subset_range (K : ℕ) : A K ⊆ range (2 ^ K) := filter_subset _ _

theorem sum_lifts {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℕ → M) :
    ∑ r ∈ lifts K, g r = ∑ w ∈ A K, (g w + g (w + 2 ^ K)) := by
  have key : ∀ h : ℕ → M,
      ∑ r ∈ range (2 ^ K), (if r ∈ A K then h r else 0) = ∑ w ∈ A K, h w := by
    intro h
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (A_subset_range K)]
  unfold lifts
  rw [sum_filter, pow_succ, mul_two, sum_range_add, sum_add_distrib]
  congr 1
  · rw [← key g]
    refine sum_congr rfl fun r hr => ?_
    rw [Nat.mod_eq_of_lt (mem_range.mp hr)]
  · rw [← key (fun w => g (w + 2 ^ K))]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hj), add_comm (2 ^ K) j]

/-- The residue generating function `f_K(ζ) = ∑_{r ∈ A K} ζ^r`. -/
noncomputable def f {R : Type*} [CommSemiring R] (K : ℕ) (ζ : R) : R := ∑ r ∈ A K, ζ ^ r

theorem sum_lifts_pow {R : Type*} [CommSemiring R] (K : ℕ) (ζ : R) :
    ∑ r ∈ lifts K, ζ ^ r = (1 + ζ ^ 2 ^ K) * f K ζ := by
  rw [sum_lifts, f, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [pow_add]; ring

/-- sk-equi §4, all `K`: `f_{K+1} = (1 + ζ^{2^K}) f_K − ∑_{killed} ζ^x`. -/
theorem f_succ {R : Type*} [CommRing R] (K : ℕ) (ζ : R) :
    f (K + 1) ζ = (1 + ζ ^ 2 ^ K) * f K ζ - ∑ x ∈ killed K, ζ ^ x := by
  rw [← sum_lifts_pow, f]
  unfold killed
  rw [← sum_sdiff (A_succ_subset K)]
  ring

/-- sk-equi §4, free `K`: `f_{K+1} = (1 + ζ^{2^K}) f_K`. -/
theorem f_succ_of_free {R : Type*} [CommSemiring R] {K : ℕ} (hK : O (K + 1) = O K) (ζ : R) :
    f (K + 1) ζ = (1 + ζ ^ 2 ^ K) * f K ζ := by
  rw [← sum_lifts_pow, f, A_succ_of_free hK]

theorem card_succ_of_free {K : ℕ} (hK : O (K + 1) = O K) : #(A (K + 1)) = 2 * #(A K) := by
  rw [A_succ_of_free hK, card_eq_sum_ones, sum_lifts, card_eq_sum_ones, mul_sum]
  exact sum_congr rfl fun _ _ => rfl

/-! ## Part 3: complete cylinders, the floor count, Theorem B -/

theorem exists_hit (K r : ℕ) : ∃ t, O K ≤ oddCount t r ∨ K ≤ t := ⟨K, Or.inr le_rfl⟩

/-- The cylinder depth: the first `t` with `O K ≤ o_t(r)` (capped at `K`). -/
noncomputable def depth (K r : ℕ) : ℕ := Nat.find (exists_hit K r)

theorem depth_le (K r : ℕ) : depth K r ≤ K := Nat.find_min' _ (Or.inr le_rfl)

theorem O_le_oc_depth {K r : ℕ} (h : Adm K r) : O K ≤ oddCount (depth K r) r := by
  rcases Nat.find_spec (exists_hit K r) with h1 | h1
  · exact h1
  · have : depth K r = K := le_antisymm (depth_le K r) h1
    rw [this]; exact h K le_rfl

theorem oc_lt_of_lt_depth {K r t : ℕ} (ht : t < depth K r) : oddCount t r < O K := by
  have := Nat.find_min (exists_hit K r) ht
  rw [not_or] at this; omega

theorem oc_depth {K r : ℕ} (h : Adm K r) : oddCount (depth K r) r = O K := by
  have h1 := O_le_oc_depth h
  rcases Nat.eq_zero_or_pos (depth K r) with h0 | h0
  · rw [h0, oc_zero] at h1 ⊢; omega
  · obtain ⟨m, hm⟩ : ∃ m, depth K r = m + 1 := ⟨depth K r - 1, by omega⟩
    have h2 := oc_lt_of_lt_depth (K := K) (r := r) (t := m) (by omega)
    have h3 := oc_succ_le m r
    rw [hm] at h1 ⊢
    omega

theorem depth_eq_of {K r t : ℕ} (htK : t ≤ K) (h1 : O K ≤ oddCount t r)
    (h2 : ∀ t' < t, oddCount t' r < O K) : depth K r = t := by
  refine le_antisymm (Nat.find_min' _ (Or.inl h1)) ?_
  by_contra hlt
  push_neg at hlt
  rcases Nat.find_spec (exists_hit K r) with h3 | h3
  · exact absurd h3 (not_le.mpr (h2 _ hlt))
  · exact absurd (lt_of_le_of_lt h3 hlt) (not_lt.mpr htK)

/-- The depth is constant on the cylinder of `r`. -/
theorem depth_congr {K r r' : ℕ} (h : Adm K r) (hr : r' % 2 ^ depth K r = r % 2 ^ depth K r) :
    depth K r' = depth K r := by
  refine depth_eq_of (depth_le K r) ?_ fun t' ht' => ?_
  · rw [oc_congr le_rfl hr]; exact O_le_oc_depth h
  · rw [oc_congr ht'.le hr]; exact oc_lt_of_lt_depth ht'

theorem cyl_mod (k b u : ℕ) (hb : b < 2 ^ k) : (b + 2 ^ k * u) % 2 ^ k = b := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem cyl_lt {K k b u : ℕ} (hk : k ≤ K) (hb : b < 2 ^ k) (hu : u < 2 ^ (K - k)) :
    b + 2 ^ k * u < 2 ^ K := by
  have h : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [h]
  calc b + 2 ^ k * u < 2 ^ k + 2 ^ k * u := by omega
    _ = 2 ^ k * (u + 1) := by ring
    _ ≤ 2 ^ k * 2 ^ (K - k) := Nat.mul_le_mul_left _ hu

/-- sk-equi Lemma 3.1, containment: the whole cylinder of an admissible `r` is admissible. -/
theorem cyl_mem {K r u : ℕ} (h : Adm K r) (hu : u < 2 ^ (K - depth K r)) :
    r % 2 ^ depth K r + 2 ^ depth K r * u ∈ A K ∧
      depth K (r % 2 ^ depth K r + 2 ^ depth K r * u) = depth K r := by
  set k := depth K r with hk
  have hb : r % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hx : (r % 2 ^ k + 2 ^ k * u) % 2 ^ k = r % 2 ^ k := cyl_mod k _ u hb
  refine ⟨mem_A.mpr ⟨cyl_lt (depth_le K r) hb hu, fun t ht => ?_⟩, ?_⟩
  · rcases le_or_gt t k with htk | htk
    · rw [oc_congr htk hx]; exact h t ht
    · calc O t ≤ O K := O_mono ht
        _ ≤ oddCount k r := O_le_oc_depth h
        _ = oddCount k (r % 2 ^ k + 2 ^ k * u) :=
          oc_congr le_rfl hx.symm
        _ ≤ oddCount t (r % 2 ^ k + 2 ^ k * u) := oc_mono htk.le _
  · exact depth_congr h hx

/-- sk-equi Lemma 3.1, floor count: each cylinder holds exactly one floor element. -/
theorem floor_count {K r : ℕ} (h : Adm K r) :
    #((range (2 ^ (K - depth K r))).filter
        fun u => r % 2 ^ depth K r + 2 ^ depth K r * u ∈ Floor K) = 1 := by
  set k := depth K r with hk
  set b := r % 2 ^ k with hb
  have hbk : b < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hob : oddCount k b = O K := by
    rw [← oc_depth h]; exact oc_congr le_rfl (Nat.mod_mod r _)
  have hy : 3 ^ oddCount k b % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have hc := AffineOddCount.exact_count_window (K - k) (shortcutStep^[k] b) (3 ^ oddCount k b)
    0 0 hy
  rw [zero_add, Nat.choose_zero_right, Nat.Ico_zero_eq_range] at hc
  rw [← hc]
  congr 1
  refine filter_congr fun u hu => ?_
  rw [mem_range] at hu
  have hm := (cyl_mem (K := K) (r := r) (u := u) h hu).1
  have hsplit : oddCount K (b + 2 ^ k * u) =
      O K + oddCount (K - k) (shortcutStep^[k] b + 3 ^ oddCount k b * u) := by
    have hK : k + (K - k) = K := by have := depth_le K r; omega
    have e1 : oddCount k (b + 2 ^ k * u) = oddCount k b :=
      oc_congr le_rfl (by rw [cyl_mod k b u hbk, Nat.mod_eq_of_lt hbk])
    have e2 := oc_add k (K - k) (b + 2 ^ k * u)
    rw [hK, CylinderBlockMoments.cyl_affine, e1] at e2
    rw [e2, hob]
  unfold Floor
  rw [mem_filter, hsplit]
  constructor
  · rintro ⟨-, h2⟩; omega
  · intro h2; exact ⟨hm, by omega⟩

/-- The cylinder label `(depth, base)` of `r`. -/
noncomputable def cyl (K r : ℕ) : ℕ × ℕ := (depth K r, r % 2 ^ depth K r)

/-- The cylinders of `A K`. -/
noncomputable def cylinders (K : ℕ) : Finset (ℕ × ℕ) := (A K).image (cyl K)

/-- The progression of a cylinder label. -/
noncomputable def cylProg (K : ℕ) (p : ℕ × ℕ) : Finset ℕ := prog p.2 (2 ^ p.1) (2 ^ (K - p.1))

theorem mem_cylProg_cyl {K r x : ℕ} (hr : r ∈ A K) (hx : x ∈ cylProg K (cyl K r)) :
    x ∈ A K ∧ cyl K x = cyl K r := by
  have h := (mem_A.mp hr).2
  unfold cylProg prog cyl at hx
  rw [mem_image] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  rw [mem_range] at hu
  obtain ⟨h1, h2⟩ := cyl_mem (u := u) h hu
  refine ⟨h1, ?_⟩
  unfold cyl
  rw [h2, cyl_mod _ _ _ (Nat.mod_lt _ (by positivity))]

theorem mem_cylProg_self {K r : ℕ} (hr : r ∈ A K) : r ∈ cylProg K (cyl K r) := by
  have hrK := (mem_A.mp hr).1
  unfold cylProg prog cyl
  rw [mem_image]
  refine ⟨r / 2 ^ depth K r, mem_range.mpr ?_, Nat.mod_add_div r _⟩
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (depth_le K r)]
  exact hrK

/-- The cylinders partition `A K`. -/
theorem A_eq_biUnion (K : ℕ) : A K = (cylinders K).biUnion (cylProg K) := by
  ext x
  rw [mem_biUnion]
  constructor
  · intro hx; exact ⟨cyl K x, mem_image_of_mem _ hx, mem_cylProg_self hx⟩
  · rintro ⟨p, hp, hx⟩
    unfold cylinders at hp
    rw [mem_image] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    exact (mem_cylProg_cyl hr hx).1

theorem cyl_disjoint (K : ℕ) : ((cylinders K : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
    (cylProg K) := by
  intro p hp p' hp' hne
  unfold cylinders at hp hp'
  rw [coe_image] at hp hp'
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨r', hr', rfl⟩ := hp'
  refine disjoint_left.mpr fun x hx hx' => hne ?_
  rw [← (mem_cylProg_cyl hr hx).2, (mem_cylProg_cyl hr' hx').2]

/-- sk-equi Lemma 3.1: the number of cylinders is `|Floor K|`. -/
theorem card_cylinders (K : ℕ) : #(cylinders K) = #(Floor K) := by
  have hsub : Floor K ⊆ A K := filter_subset _ _
  have himg : cylinders K = (Floor K).image (cyl K) := by
    refine (image_subset_image hsub).antisymm' fun p hp => ?_
    rw [mem_image] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    have h := (mem_A.mp hr).2
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [floor_count h]; norm_num :
      0 < #((range (2 ^ (K - depth K r))).filter
        fun u => r % 2 ^ depth K r + 2 ^ depth K r * u ∈ Floor K))
    rw [mem_filter, mem_range] at hu
    refine mem_image.mpr ⟨_, hu.2, ?_⟩
    refine (mem_cylProg_cyl hr ?_).2
    unfold cylProg prog cyl
    exact mem_image.mpr ⟨u, mem_range.mpr hu.1, rfl⟩
  rw [himg]
  refine card_image_of_injOn fun f1 h1 f2 h2 he => ?_
  have h1A := hsub h1
  have h2' := mem_cylProg_self (hsub h2)
  rw [← he] at h2'
  have h1' := mem_cylProg_self h1A
  unfold cylProg prog cyl at h1' h2'
  rw [mem_image] at h1' h2'
  obtain ⟨u1, hu1, e1⟩ := h1'
  obtain ⟨u2, hu2, e2⟩ := h2'
  have hle := floor_count (mem_A.mp h1A).2
  have hu : u1 = u2 := by
    apply card_le_one.mp hle.le
    · rw [mem_filter]; exact ⟨hu1, by rw [e1]; exact h1⟩
    · rw [mem_filter]; exact ⟨hu2, by rw [e2]; exact h2⟩
  rw [← e1, ← e2, hu]

/-- sk-equi Theorem B, count form: for odd `q`, `2 ∑_x |q c_x − |A K|| ≤ q² |Floor K|`. -/
theorem dev_A_le (q : ℕ) [NeZero q] (hq : Odd q) (K : ℕ) :
    2 * ∑ c : ZMod q, |(q : ℤ) * classCount q (A K) c - #(A K)| ≤ #(Floor K) * (q : ℤ) ^ 2 := by
  have h := union_dev q (cylinders K) (fun p => p.2) (fun p => 2 ^ p.1) (fun p => 2 ^ (K - p.1))
    (fun p _ => by positivity) (fun p _ => isUnit_two_pow q p.1 hq) (cyl_disjoint K)
  have hb : (cylinders K).biUnion (fun p => prog p.2 (2 ^ p.1) (2 ^ (K - p.1))) = A K :=
    (A_eq_biUnion K).symm
  rw [hb] at h
  rw [← card_cylinders K]
  have h2 : 2 * ∑ p ∈ cylinders K, 2 * ((2 ^ (K - p.1) % q : ℕ) : ℤ) *
      ((q : ℤ) - (2 ^ (K - p.1) % q : ℕ)) ≤ #(cylinders K) * (q : ℤ) ^ 2 := by
    rw [mul_sum]
    calc ∑ p ∈ cylinders K, 2 * (2 * ((2 ^ (K - p.1) % q : ℕ) : ℤ) *
          ((q : ℤ) - (2 ^ (K - p.1) % q : ℕ)))
        ≤ ∑ _p ∈ cylinders K, (q : ℤ) ^ 2 := sum_le_sum fun p _ => by
          nlinarith [four_mul_le q (2 ^ (K - p.1) % q)]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  linarith

/-- sk-equi Theorem B: `tv(A K mod q) ≤ q |Floor K| / (4 |A K|)` for odd `q`. -/
theorem tv_A_le (q : ℕ) [NeZero q] (hq : Odd q) (K : ℕ) (hA : 0 < #(A K)) :
    tv q (A K) ≤ q * #(Floor K) / (4 * #(A K)) := by
  rw [tv_eq q _ hA]
  have h := dev_A_le q hq K
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hA' : (0 : ℝ) < #(A K) := by exact_mod_cast hA
  have h' : 2 * ((∑ c : ZMod q, |(q : ℤ) * classCount q (A K) c - #(A K)| : ℤ) : ℝ) ≤
      #(Floor K) * (q : ℝ) ^ 2 := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end CollatzConjecture.SurvivorCylinders

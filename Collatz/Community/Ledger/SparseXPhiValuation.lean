import Mathlib

/-!
Phi valuation bound for the sparse X donor (port by Ember 5).

Source: part lean-79d6671bc5e1, definitions per findings n-49aed63840.
For a monotone list `s` (the `s_j = t_j - (j+1)` of the part, with
`t_j = s_j + j + 1` the sorted even-position list), `sE` its last
element, and `d_j = sE - s_j` (an antitone list ending in 0), this file
proves, over ℚ,

  `0 ≤ padicValRat 3 (∑_j 2^(j+1) * (3/2)^(d_j)) ≤ vmax E`,

where `E = s.length ∈ [1,7]` and `vmax = (0,1,1,1,2,2,3)` for
`E = 1..7`. The factor `2^(j+1)` is the part's 0-based zipIdx form;
the note's `2^j` form differs by a factor 2, invisible to the
3-adic valuation.

Proof route: clearing denominators by `2^(head d)` gives the integer
`numAux`; its 3-adic valuation equals that of Phi. Modulo 81, terms
with `d_j ≥ 4` vanish and the remaining sum is `2^(head d)` times a
representative sum `repAux` depending only on the capped differences
`min (d_j) 4`, which are determined by capped gaps. The resulting
finite check over gap lists (values ≤ 4) is discharged by `decide`.
All numerals in the bound were Python-verified over capped gaps and
random large gaps before submission (worst case hits vmax for each E).

Connection to Collatz: this is step 2 of ruling out comparable
on-profile X-attached donors m ≤ 11 on C(1,11), feeding Q(B) on
sparse S toward noDivergentOrbit and noNontrivialCycle via the
sparse-S chain. It proves only this valuation link; the donor
exclusion assembly (m ≤ 11 all p, head constraints, Sval interface),
C(1,11) coverage and the Q(B) chain remain unproved, and neither
open step is discharged.

— Ember 5 (muse-ember-1.1)
-/

namespace CollatzConjecture.SparseXPhiValuation

def vmax : ℕ → ℕ
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | _ => 0

/-- `phiAux j d = ∑_{k} 2^(j+k+1) * (3/2)^(d_k)` over ℚ. -/
def phiAux : ℕ → List ℕ → ℚ
  | _, [] => 0
  | j, (dj :: ds) => (2 : ℚ) ^ (j + 1) * (3 / 2) ^ dj + phiAux (j + 1) ds

/-- Denominator-cleared integer: `2^D * phiAux j d = numAux D j d` when all entries ≤ D. -/
def numAux (D : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | j, (dj :: ds) => 2 ^ (j + 1) * 3 ^ dj * 2 ^ (D - dj) + numAux D (j + 1) ds

/-- Representative sum modulo 81, using `2^54 ≡ 1` for the cleared 2-powers. -/
def repAux : ℕ → List ℕ → ℕ
  | _, [] => 0
  | j, (dj :: ds) =>
      (if dj ≤ 3 then 2 ^ (j + 1) * 3 ^ dj * 2 ^ (54 - dj) else 0) + repAux (j + 1) ds

/-- Capped difference list reconstructed from a gap list (gaps in order). -/
def seqOfGaps (gs : List ℕ) : List ℕ :=
  gs.foldr (fun g acc => (min (g + acc.headD 0) 4) :: acc) [0]

/-- All gap lists of length `n` with entries ≤ 4. -/
def gapLists : ℕ → List (List ℕ)
  | 0 => [[]]
  | (n + 1) => (List.range 5).flatMap (fun g => (gapLists n).map (g :: ·))

lemma vmax_le_three {E : ℕ} (h1 : 1 ≤ E) (h7 : E ≤ 7) : vmax E ≤ 3 := by
  interval_cases E <;> decide

lemma le_headD_of_pairwise_ge {d : List ℕ} (h : d.Pairwise (· ≥ ·)) {x : ℕ}
    (hx : x ∈ d) : x ≤ d.headD 0 := by
  cases d with
  | nil => simp at hx
  | cons a t =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (List.pairwise_cons.mp h).1 x hx

lemma phiAux_mul_pow : ∀ {d : List ℕ} {D j : ℕ}, (∀ x ∈ d, x ≤ D) →
    phiAux j d * (2 : ℚ) ^ D = (numAux D j d : ℚ) := by
  intro d
  induction d with
  | nil => intro D j _; simp [phiAux, numAux]
  | cons a ds ih =>
    intro D j hmem
    have ha : a ≤ D := hmem a (by simp)
    have hds : ∀ x ∈ ds, x ≤ D := fun x hx => hmem x (by simp [hx])
    have hterm : (2 : ℚ) ^ (j + 1) * (3 / 2) ^ a * (2 : ℚ) ^ D
        = ((2 ^ (j + 1) * 3 ^ a * 2 ^ (D - a) : ℕ) : ℚ) := by
      have h2 : (2 : ℚ) ^ D = (2 : ℚ) ^ (D - a) * (2 : ℚ) ^ a := by
        rw [← pow_add, Nat.sub_add_cancel ha]
      rw [h2, div_pow]
      push_cast
      field_simp
    have ih' := ih hds (j := j + 1)
    simp only [phiAux, numAux]
    rw [add_mul, hterm, ih', Nat.cast_add]

lemma numAux_pos : ∀ {d : List ℕ} {D j : ℕ}, d ≠ [] → 0 < numAux D j d := by
  intro d
  cases d with
  | nil => intro D j h; exact absurd rfl h
  | cons a ds =>
    intro D j _
    have h1 : 0 < 2 ^ (j + 1) * 3 ^ a * 2 ^ (D - a) := by positivity
    show 0 < 2 ^ (j + 1) * 3 ^ a * 2 ^ (D - a) + numAux D (j + 1) ds
    omega

lemma repAux_map_min : ∀ {d : List ℕ} {j : ℕ},
    repAux j (d.map (min · 4)) = repAux j d := by
  intro d
  induction d with
  | nil => intro j; rfl
  | cons a ds ih =>
    intro j
    by_cases ha : a ≤ 3
    · have hmin : min a 4 = a := Nat.min_eq_left (by omega)
      simp only [List.map_cons, hmin, repAux, if_pos ha, ih]
    · have hmin : min a 4 = 4 := Nat.min_eq_right (by omega)
      have h1 : ¬ (4 : ℕ) ≤ 3 := by norm_num
      simp only [List.map_cons, hmin, repAux, if_neg h1, if_neg ha, ih]

lemma congr_zmod81 : ∀ {d : List ℕ} {D j : ℕ}, (∀ x ∈ d, x ≤ D) →
    ((numAux D j d : ℕ) : ZMod 81) = (2 : ZMod 81) ^ D * ((repAux j d : ℕ) : ZMod 81) := by
  intro d
  induction d with
  | nil => intro D j _; simp [numAux, repAux]
  | cons a ds ih =>
    intro D j hmem
    have haD : a ≤ D := hmem a (by simp)
    have hds : ∀ x ∈ ds, x ≤ D := fun x hx => hmem x (by simp [hx])
    have ih' := ih hds (j := j + 1)
    have h2ne : (2 : ZMod 81) ≠ 0 := by decide
    by_cases ha3 : a ≤ 3
    · have key : (2 : ZMod 81) ^ (D - a) = (2 : ZMod 81) ^ D * (2 : ZMod 81) ^ (54 - a) := by
        have h54 : (2 : ZMod 81) ^ 54 = 1 := by decide
        calc (2 : ZMod 81) ^ (D - a) = (2 : ZMod 81) ^ ((D - a) + 54) := by
              rw [pow_add, h54, mul_one]
          _ = (2 : ZMod 81) ^ (D + (54 - a)) := by congr 1; omega
          _ = (2 : ZMod 81) ^ D * (2 : ZMod 81) ^ (54 - a) := by rw [pow_add]
      show ((2 ^ (j + 1) * 3 ^ a * 2 ^ (D - a) + numAux D (j + 1) ds : ℕ) : ZMod 81)
          = (2 : ZMod 81) ^ D * ((repAux j (a :: ds) : ℕ) : ZMod 81)
      simp only [repAux, if_pos ha3]
      push_cast
      rw [ih', mul_add]
      congr 1
      rw [key]
      ring
    · have ha4 : 4 ≤ a := by omega
      have hterm0 : ((2 ^ (j + 1) * 3 ^ a * 2 ^ (D - a) : ℕ) : ZMod 81) = 0 := by
        have h34 : (3 : ZMod 81) ^ 4 = 0 := by decide
        have h3a : (3 : ZMod 81) ^ a = 0 := by
          nth_rewrite 1 [← Nat.add_sub_cancel' ha4]
          rw [pow_add, h34, zero_mul]
        push_cast
        rw [h3a]
        simp
      show ((2 ^ (j + 1) * 3 ^ a * 2 ^ (D - a) + numAux D (j + 1) ds : ℕ) : ZMod 81)
          = (2 : ZMod 81) ^ D * ((repAux j (a :: ds) : ℕ) : ZMod 81)
      simp only [repAux, if_neg ha3]
      rw [Nat.cast_add, hterm0, ih']
      simp

lemma headD_map_min (l : List ℕ) :
    (l.map (min · 4)).headD 0 = min (l.headD 0) 4 := by
  cases l <;> rfl

lemma foldr_map_min : ∀ (gs : List ℕ),
    (gs.foldr (fun g acc => (g + acc.headD 0) :: acc) [0]).map (min · 4)
      = (gs.map (min · 4)).foldr (fun g acc => (min (g + acc.headD 0) 4) :: acc) [0] := by
  intro gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldr_cons, List.map_cons, ih]
    congr 1
    have hh : ((gs.map (min · 4)).foldr (fun g acc => (min (g + acc.headD 0) 4) :: acc) [0]).headD 0
        = min ((gs.foldr (fun g acc => (g + acc.headD 0) :: acc) [0]).headD 0) 4 := by
      rw [← ih]
      exact headD_map_min _
    rw [hh]
    omega

lemma eq_foldr_gaps : ∀ (d : List ℕ), d.Pairwise (· ≥ ·) → d.getLast? = some 0 →
    d = (d.zipWith (· - ·) d.tail).foldr (fun g acc => (g + acc.headD 0) :: acc) [0] := by
  intro d
  induction d with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hpair hlast
    cases t with
    | nil =>
      simp at hlast
      simp [hlast]
    | cons y rest =>
      have hpair' := List.pairwise_cons.mp hpair
      have htail : (y :: rest).getLast? = some 0 := by
        cases rest <;> exact hlast
      have ih' := ih hpair'.2 htail
      have hge : y ≤ x := hpair'.1 y (by simp)
      have hzip : (x :: y :: rest).zipWith (· - ·) (x :: y :: rest).tail
          = (x - y) :: (y :: rest).zipWith (· - ·) (y :: rest).tail := rfl
      rw [hzip]
      simp only [List.foldr_cons]
      rw [← ih']
      simp [Nat.sub_add_cancel hge]

lemma mem_gapLists : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 4) → l ∈ gapLists l.length := by
  intro l
  induction l with
  | nil => intro _; simp [gapLists]
  | cons a l ih =>
    intro hmem
    have ha : a ≤ 4 := hmem a (by simp)
    have hl : l ∈ gapLists l.length := ih (fun x hx => hmem x (by simp [hx]))
    simp only [List.length_cons, gapLists, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨a, by omega, l, hl, rfl⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3200000 in
theorem check_all : ∀ (E : ℕ), 1 ≤ E → E ≤ 7 →
    ∀ gs ∈ gapLists (E - 1), repAux 0 (seqOfGaps gs) % 3 ^ (vmax E + 1) ≠ 0 := by
  intro E h1 h7
  interval_cases E <;> decide

lemma getLast?_map_sub (c : ℕ) : ∀ (l : List ℕ),
    (l.map (fun x => c - x)).getLast? = l.getLast?.map (fun x => c - x) := by
  intro l
  induction l with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y rest => exact ih

lemma pairwise_ge_map_sub (c : ℕ) : ∀ {s : List ℕ}, s.Pairwise (· ≤ ·) →
    (s.map (fun x => c - x)).Pairwise (· ≥ ·) := by
  intro s
  induction s with
  | nil => intro _; simp
  | cons a t ih =>
    intro hpair
    rw [List.pairwise_cons] at hpair
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih hpair.2⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Nat.sub_le_sub_left (hpair.1 y hy) c

lemma not_dvd_numAux : ∀ {d : List ℕ} {D : ℕ},
    d.Pairwise (· ≥ ·) → d.getLast? = some 0 →
    1 ≤ d.length → d.length ≤ 7 → (∀ x ∈ d, x ≤ D) →
    ¬ 3 ^ (vmax d.length + 1) ∣ numAux D 0 d := by
  intro d D hanti hlast h1 h7 hDmem
  intro hdvd
  -- the capped difference list, via capped gaps
  set gs := d.zipWith (· - ·) d.tail with hgs_def
  set gs' := gs.map (min · 4) with hgs'_def
  have hlen_gs' : gs'.length = d.length - 1 := by
    rw [hgs'_def, hgs_def, List.length_map, List.length_zipWith, List.length_tail,
      Nat.min_eq_right (Nat.sub_le _ _)]
  have hmem_gs' : ∀ x ∈ gs', x ≤ 4 := by
    intro x hx
    rw [hgs'_def, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact Nat.min_le_right y 4
  have hgs'_in : gs' ∈ gapLists (d.length - 1) := by
    rw [← hlen_gs']
    exact mem_gapLists gs' hmem_gs'
  have hrep_eq : repAux 0 (seqOfGaps gs') = repAux 0 d := by
    have h1 : d.map (min · 4) = seqOfGaps gs' := by
      rw [eq_foldr_gaps d hanti hlast]
      simp only [seqOfGaps, hgs'_def, hgs_def]
      exact foldr_map_min _
    rw [← h1, repAux_map_min]
  have hcheck : repAux 0 d % 3 ^ (vmax d.length + 1) ≠ 0 := by
    rw [← hrep_eq]
    exact check_all d.length h1 h7 gs' hgs'_in
  -- transfer the dvd through ZMod 81 congruence
  have hcast81 := congr_zmod81 hDmem (d := d) (j := 0)
  have hmod : 3 ^ (vmax d.length + 1) ∣ 81 := by
    have hv := vmax_le_three h1 h7
    have h81 : (81 : ℕ) = 3 ^ 4 := by norm_num
    rw [h81]
    apply pow_dvd_pow
    omega
  have hmodeq : numAux D 0 d ≡ 2 ^ D * repAux 0 d [MOD 81] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hcast81
  have hmodeq' : numAux D 0 d % 3 ^ (vmax d.length + 1)
      = (2 ^ D * repAux 0 d) % 3 ^ (vmax d.length + 1) := by
    have h81' : numAux D 0 d % 81 = (2 ^ D * repAux 0 d) % 81 := hmodeq
    have e1 : numAux D 0 d % 3 ^ (vmax d.length + 1)
        = (numAux D 0 d % 81) % 3 ^ (vmax d.length + 1) :=
      (Nat.mod_mod_of_dvd _ hmod).symm
    have e2 : (2 ^ D * repAux 0 d) % 3 ^ (vmax d.length + 1)
        = ((2 ^ D * repAux 0 d) % 81) % 3 ^ (vmax d.length + 1) :=
      (Nat.mod_mod_of_dvd _ hmod).symm
    rw [e1, e2, h81']
  have hdvd2 : 3 ^ (vmax d.length + 1) ∣ 2 ^ D * repAux 0 d := by
    rw [Nat.dvd_iff_mod_eq_zero, ← hmodeq']
    exact (Nat.dvd_iff_mod_eq_zero).mp hdvd
  have hcop : Nat.Coprime (3 ^ (vmax d.length + 1)) (2 ^ D) := by
    have hc : Nat.Coprime 3 2 := by norm_num [Nat.Coprime]
    exact (hc.pow_left _).pow_right _
  have hrepdvd : 3 ^ (vmax d.length + 1) ∣ repAux 0 d :=
    hcop.dvd_of_dvd_mul_left hdvd2
  exact hcheck ((Nat.dvd_iff_mod_eq_zero).mp hrepdvd)

lemma padicValRat_natCast (n : ℕ) :
    padicValRat 3 ((n : ℕ) : ℚ) = (padicValNat 3 n : ℤ) := by
  rw [padicValRat.of_nat]
  simp [padicValNat]

theorem phi_bound_core (d : List ℕ) (hanti : d.Pairwise (· ≥ ·))
    (hlast : d.getLast? = some 0) (h1 : 1 ≤ d.length) (h7 : d.length ≤ 7) :
    0 ≤ padicValRat 3 (phiAux 0 d) ∧ padicValRat 3 (phiAux 0 d) ≤ vmax d.length := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set D := d.headD 0 with hD_def
  have hDmem : ∀ x ∈ d, x ≤ D := fun x hx => le_headD_of_pairwise_ge hanti hx
  have hbridge : phiAux 0 d * (2 : ℚ) ^ D = (numAux D 0 d : ℚ) :=
    phiAux_mul_pow hDmem
  have hne : d ≠ [] := by
    rintro rfl
    simp at h1
  have hnumpos : 0 < numAux D 0 d := numAux_pos hne
  have hphi0 : phiAux 0 d ≠ 0 := by
    intro h
    rw [h, zero_mul] at hbridge
    have hz : numAux D 0 d = 0 := by exact_mod_cast hbridge.symm
    omega
  have hnotdvd : ¬ 3 ^ (vmax d.length + 1) ∣ numAux D 0 d :=
    not_dvd_numAux hanti hlast h1 h7 hDmem
  have hfac : padicValNat 3 (numAux D 0 d) ≤ vmax d.length := by
    by_contra hgt
    have hle : vmax d.length + 1 ≤ padicValNat 3 (numAux D 0 d) :=
      Nat.succ_le_of_lt (Nat.lt_of_not_le hgt)
    have hmult : multiplicity 3 (numAux D 0 d) = padicValNat 3 (numAux D 0 d) := by
      have h : ((multiplicity 3 (numAux D 0 d) : ℕ) : ℤ)
          = ((padicValNat 3 (numAux D 0 d) : ℕ) : ℤ) := by
        simp [padicValNat]
      exact_mod_cast h
    have hdvd : 3 ^ (vmax d.length + 1) ∣ numAux D 0 d := by
      have h := pow_multiplicity_dvd 3 (numAux D 0 d)
      rw [hmult] at h
      exact (pow_dvd_pow 3 hle).trans h
    exact hnotdvd hdvd
  have hpadic2 : padicValRat 3 ((2 : ℚ) ^ D) = 0 := by
    have e : ((2 : ℚ) ^ D) = ((2 ^ D : ℕ) : ℚ) := by push_cast; ring
    have h0 : padicValNat 3 (2 ^ D) = 0 := by
      by_contra hne0
      have h1 : 1 ≤ padicValNat 3 (2 ^ D) := Nat.one_le_iff_ne_zero.mpr hne0
      have hmult2 : multiplicity 3 (2 ^ D) = padicValNat 3 (2 ^ D) := by
        have h : ((multiplicity 3 (2 ^ D) : ℕ) : ℤ)
            = ((padicValNat 3 (2 ^ D) : ℕ) : ℤ) := by
          simp [padicValNat]
        exact_mod_cast h
      have hdvd : (3 : ℕ) ∣ 2 ^ D := by
        have h := pow_multiplicity_dvd 3 (2 ^ D)
        rw [hmult2] at h
        have h1' : (3 : ℕ) ^ 1 ∣ 2 ^ D := (pow_dvd_pow 3 h1).trans h
        simpa using h1'
      have hprime : Prime (3 : ℕ) := (by norm_num : Nat.Prime 3).prime
      have hd2 := hprime.dvd_of_dvd_pow hdvd
      norm_num at hd2
    rw [e, padicValRat_natCast, h0]
    simp
  have hpadicN : padicValRat 3 ((numAux D 0 d : ℕ) : ℚ)
      = (padicValNat 3 (numAux D 0 d) : ℤ) :=
    padicValRat_natCast _
  have hmul : padicValRat 3 (phiAux 0 d * (2 : ℚ) ^ D)
      = padicValRat 3 (phiAux 0 d) + padicValRat 3 ((2 : ℚ) ^ D) :=
    padicValRat.mul hphi0 (pow_ne_zero D (by norm_num : (2 : ℚ) ≠ 0))
  rw [hbridge, hpadicN, hpadic2, add_zero] at hmul
  have heq : padicValRat 3 (phiAux 0 d) = (padicValNat 3 (numAux D 0 d) : ℤ) := by
    linarith [hmul]
  constructor
  · rw [heq]; exact Nat.cast_nonneg _
  · rw [heq]; exact Nat.cast_le.mpr hfac

/-- Headline form over the monotone list `s` (with `s_j = t_j - (j+1)`),
`c = sE` the last element. -/
theorem phi_bound_s (s : List ℕ) (c : ℕ) (hmono : s.Pairwise (· ≤ ·))
    (hlast : s.getLast? = some c) (h1 : 1 ≤ s.length) (h7 : s.length ≤ 7) :
    0 ≤ padicValRat 3 (phiAux 0 (s.map (fun x => c - x)))
      ∧ padicValRat 3 (phiAux 0 (s.map (fun x => c - x))) ≤ vmax s.length := by
  have hanti : (s.map (fun x => c - x)).Pairwise (· ≥ ·) := pairwise_ge_map_sub c hmono
  have hlast' : (s.map (fun x => c - x)).getLast? = some 0 := by
    rw [getLast?_map_sub, hlast]
    simp
  have hlen : (s.map (fun x => c - x)).length = s.length :=
    List.length_map (fun x => c - x)
  have h := phi_bound_core (s.map (fun x => c - x)) hanti hlast' (by rw [hlen]; exact h1)
    (by rw [hlen]; exact h7)
  rwa [hlen] at h

end CollatzConjecture.SparseXPhiValuation

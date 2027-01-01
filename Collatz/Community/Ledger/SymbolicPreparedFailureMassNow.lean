import Collatz.Community.Ledger.SymbolicFiniteWordMassNow

namespace CollatzConjecture.SymbolicPreparedFailureMassNow
open Function SymbolicAffineFairBits SymbolicFiniteFailureNow SymbolicFiniteWordMassNow
open SymbolicSurvivalDirectNow Classical
open SymbolicAffineMerger (step)
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

theorem exact_phase (f : ℕ → ℤ) (delta : Delta f) (s : State) (w : List Bool) :
    ∃ a : ℕ, a < 2^w.length ∧ ∀ i : ℕ, follows s (f i) w ↔ i%2^w.length=a := by
  obtain ⟨r,hr⟩ := word_cylinder s w
  obtain ⟨a,k,ha,hk⟩ := PreparedQuotientPhase.lift_base f delta r w.length
  refine ⟨a,ha,?_⟩
  intro i
  rw [hr]
  constructor
  · rintro ⟨z,hz⟩
    have he := (delta_residue_iff f delta w.length i a).1
      ⟨z-k,by linear_combination hz-hk⟩
    simpa only [Nat.mod_eq_of_lt ha] using he
  · intro he
    have he' : i%2^w.length=a%2^w.length := by rwa [Nat.mod_eq_of_lt ha]
    obtain ⟨z,hz⟩ := (delta_residue_iff f delta w.length i a).2 he'
    exact ⟨k+z,by linear_combination hz+hk⟩

def phase (f : ℕ → ℤ) (delta : Delta f) (s : State) (w : List Bool) : ℕ :=
  Classical.choose (exact_phase f delta s w)

theorem phase_lt (f : ℕ → ℤ) (delta : Delta f) (s : State) (w : List Bool) :
    phase f delta s w < 2^w.length :=
  (Classical.choose_spec (exact_phase f delta s w)).1

theorem phase_iff (f : ℕ → ℤ) (delta : Delta f) (s : State) (w : List Bool) (i : ℕ) :
    follows s (f i) w ↔ i%2^w.length=phase f delta s w :=
  (Classical.choose_spec (exact_phase f delta s w)).2 i

theorem phase_inj (f : ℕ → ℤ) (delta : Delta f) (s : State) (v w : List Bool)
    (hlen : v.length=w.length) (h : phase f delta s v=phase f delta s w) : v=w := by
  have hv := (phase_iff f delta s v (phase f delta s v)).2
    (Nat.mod_eq_of_lt (phase_lt f delta s v))
  have hw := (phase_iff f delta s w (phase f delta s v)).2 (by
    rw [←hlen,Nat.mod_eq_of_lt (phase_lt f delta s v),h])
  exact word_unique s _ v w hlen hv hw

def badPhases (f : ℕ → ℤ) (delta : Delta f) (s : State) (H : ℕ) : Finset ℕ :=
  (badWords s H).image (phase f delta s)

theorem badPhases_card (f : ℕ → ℤ) (delta : Delta f) (s : State) (H : ℕ) :
    (badPhases f delta s H).card=(badWords s H).card := by
  unfold badPhases
  apply Finset.card_image_of_injOn
  intro v hv w hw he
  exact phase_inj f delta s v w (((mem_bad s H v).1 hv).1.trans ((mem_bad s H w).1 hw).1.symm) he

theorem badPhases_lt (f : ℕ → ℤ) (delta : Delta f) (s : State) (H r : ℕ)
    (hr : r∈badPhases f delta s H) : r < 2^H := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hr
  have hh := phase_lt f delta s w
  rwa [((mem_bad s H w).1 hw).1] at hh

def syms (R : Finset ℕ) (M X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i => i%M∈R)

def failures (f : ℕ → ℤ) (s : State) (H X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i => step^[H] (f i)≠step^[H] (other s (f i)))

private theorem sym_iff (f : ℕ → ℤ) (delta : Delta f) (s : State) (H i : ℕ) :
    i%2^H∈badPhases f delta s H ↔
      ∃ w : List Bool, w∈badWords s H ∧ follows s (f i) w := by
  unfold badPhases
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
    refine ⟨w,hw,(phase_iff f delta s w i).2 ?_⟩
    rw [((mem_bad s H w).1 hw).1]
    exact he.symm
  · rintro ⟨w,hw,hf⟩
    have hh := (phase_iff f delta s w i).1 hf
    rw [((mem_bad s H w).1 hw).1] at hh
    exact Finset.mem_image.mpr ⟨w,hw,hh.symm⟩

theorem failures_subset (f : ℕ → ℤ) (delta : Delta f) (s : State) (H X : ℕ) :
    failures f s H X⊆syms (badPhases f delta s H) (2^H) X := by
  intro i hi
  obtain ⟨hir,hin⟩ := Finset.mem_filter.mp hi
  obtain ⟨w,hw,hf⟩ := word_exists s (f i) H
  have hbad : trace s w≠(0,0) := by
    intro ha
    apply hin
    simpa only [hw] using absorbed_meeting s (f i) w hf ha
  exact Finset.mem_filter.mpr ⟨hir,(sym_iff f delta s H i).2 ⟨w,(mem_bad s H w).2 ⟨hw,hbad⟩,hf⟩⟩

theorem accidental_bound (f : ℕ → ℤ) (delta : Delta f) (hf : Injective f) (s : State) (H X : ℕ) :
    ((syms (badPhases f delta s H) (2^H) X) \ failures f s H X).card ≤
      (badPhases f delta s H).card := by
  let S := (syms (badPhases f delta s H) (2^H) X) \ failures f s H X
  let g : ℕ → ℕ := fun i => i%2^H
  have hm : S.image g⊆badPhases f delta s H := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
  have hinj : Set.InjOn g S := by
    intro i hi j hj he
    change i%2^H=j%2^H at he
    by_contra hne
    obtain ⟨hiS,hiF⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hjS,hjF⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hir,hib⟩ := Finset.mem_filter.mp hiS
    obtain ⟨hjr,hjb⟩ := Finset.mem_filter.mp hjS
    obtain ⟨w,hw,hwi⟩ := (sym_iff f delta s H i).1 hib
    have hwlen := ((mem_bad s H w).1 hw).1
    have hwj : follows s (f j) w := (phase_iff f delta s w j).2 (by
      rw [hwlen,←he]
      simpa only [hwlen] using (phase_iff f delta s w i).1 hwi)
    have hmi : step^[H] (f i)=step^[H] (other s (f i)) := by
      by_contra hh
      exact hiF (Finset.mem_filter.mpr ⟨hir,hh⟩)
    have hmj : step^[H] (f j)=step^[H] (other s (f j)) := by
      by_contra hh
      exact hjF (Finset.mem_filter.mpr ⟨hjr,hh⟩)
    have hab := two_meetings s (f i) (f j) w hwi hwj (fun h => hne (hf h))
      (by simpa only [hwlen] using hmi) (by simpa only [hwlen] using hmj)
    exact ((mem_bad s H w).1 hw).2 hab
  change S.card ≤ _
  rw [←Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hm

private theorem mod_add_mul (M r j : ℕ) (hr : r < M) : (r+M*j)%M=r := by
  rw [Nat.add_mod]
  simp [Nat.mod_eq_of_lt hr]

theorem syms_bounds (R : Finset ℕ) (M X : ℕ) (hM : 0 < M) (hR : ∀ r∈R, r < M) :
    R.card*(X/M) ≤ (syms R M X).card ∧
    (syms R M X).card ≤ R.card*(X/M+1) := by
  constructor
  · let P := R.product (Finset.range (X/M))
    let g : ℕ×ℕ → ℕ := fun p => p.1+M*p.2
    have hs : P.image g⊆syms R M X := by
      intro x hx
      obtain ⟨⟨r,j⟩,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hr,hj⟩ := Finset.mem_product.mp hp
      have hj' := Finset.mem_range.mp hj
      have hr' := hR r hr
      have hlt : r+M*j < M*(X/M) := calc
        r+M*j < M+M*j := Nat.add_lt_add_right hr' _
        _=M*(j+1) := by ring
        _≤M*(X/M) := Nat.mul_le_mul_left _ (by omega)
      have hle : M*(X/M) ≤ X := by have he := Nat.mod_add_div X M; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt.trans_le hle),by
        change (r+M*j)%M∈R
        rwa [mod_add_mul M r j hr']⟩
    have hinj : Set.InjOn g P := by
      intro a ha b hb he
      obtain ⟨haR,_⟩ := Finset.mem_product.mp ha
      obtain ⟨hbR,_⟩ := Finset.mem_product.mp hb
      change a.1+M*a.2=b.1+M*b.2 at he
      have he0 := congrArg (fun x : ℕ => x%M) he
      rw [mod_add_mul M a.1 a.2 (hR _ haR),mod_add_mul M b.1 b.2 (hR _ hbR)] at he0
      apply Prod.ext he0
      rw [he0] at he
      exact mul_left_cancel₀ (Nat.ne_of_gt hM) (Nat.add_left_cancel he)
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injOn hinj] at hc
    change (R.product (Finset.range (X/M))).card ≤ (syms R M X).card at hc
    have hp := Finset.card_product R (Finset.range (X/M))
    change (R.product (Finset.range (X/M))).card = R.card*(Finset.range (X/M)).card at hp
    rw [Finset.card_range] at hp
    rw [hp] at hc
    exact hc
  · let P := R.product (Finset.range (X/M+1))
    let g : ℕ → ℕ×ℕ := fun i => (i%M,i/M)
    have hs : (syms R M X).image g⊆P := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hir,him⟩ := Finset.mem_filter.mp hi
      apply Finset.mem_product.mpr
      exact ⟨him,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (Finset.mem_range.mp hir))))⟩
    have hinj : Injective g := by
      intro i j he
      have h0 := congrArg Prod.fst he
      have h1 := congrArg Prod.snd he
      change i%M=j%M at h0
      change i/M=j/M at h1
      calc
        i=i%M+M*(i/M) := (Nat.mod_add_div i M).symm
        _=j%M+M*(j/M) := by rw [h0,h1]
        _=j := Nat.mod_add_div j M
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hinj] at hc
    change (syms R M X).card ≤ (R.product (Finset.range (X/M+1))).card at hc
    have hp := Finset.card_product R (Finset.range (X/M+1))
    change (R.product (Finset.range (X/M+1))).card = R.card*(Finset.range (X/M+1)).card at hp
    rw [Finset.card_range] at hp
    rw [hp] at hc
    exact hc

theorem actual_count_bounds (f : ℕ → ℤ) (delta : Delta f) (hf : Injective f) (s : State) (H X : ℕ) :
    (badWords s H).card*(X/2^H) ≤ (failures f s H X).card+(badWords s H).card ∧
    (failures f s H X).card ≤ (badWords s H).card*(X/2^H+1) := by
  let R := badPhases f delta s H
  let S := syms R (2^H) X
  let F := failures f s H X
  have hsub : F⊆S := failures_subset f delta s H X
  have hc : R.card=(badWords s H).card := badPhases_card f delta s H
  have hb := syms_bounds R (2^H) X (by positivity) (badPhases_lt f delta s H)
  have ha : (S\F).card ≤ R.card := accidental_bound f delta hf s H X
  have he : (S\F).card+F.card=S.card := Finset.card_sdiff_add_card_eq_card hsub
  change _ ≤ F.card+_ ∧ F.card ≤ _
  change R.card*(X/2^H) ≤ S.card ∧ S.card ≤ R.card*(X/2^H+1) at hb
  rw [←hc]
  exact ⟨by omega, (Finset.card_le_card hsub).trans hb.2⟩

theorem actual_count_upper (f : ℕ → ℤ) (delta : Delta f) (s : State) (H X : ℕ) :
    (failures f s H X).card ≤ (badWords s H).card*(X/2^H+1) := by
  have h := (syms_bounds (badPhases f delta s H) (2^H) X (by positivity)
    (badPhases_lt f delta s H)).2
  rw [badPhases_card] at h
  exact (Finset.card_le_card (failures_subset f delta s H X)).trans h

theorem actual_mass_exact_upper (f : ℕ → ℤ) (delta : Delta f) (s : State) (H X : ℕ) (hX : 0 < X) :
    ((failures f s H X).card:ℝ)/(X:ℝ) ≤ surv absorb H s+((badWords s H).card:ℝ)/(X:ℝ) := by
  let M : ℕ := 2^H
  let k : ℕ := (badWords s H).card
  have hM : 0 < M := by dsimp [M]; positivity
  have hMR : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have hXR : (0:ℝ) < (X:ℝ) := by exact_mod_cast hX
  have hpow : (M:ℝ)=(2:ℝ)^H := by simp [M]
  have hc := actual_count_upper f delta s H X
  change (failures f s H X).card ≤ k*(X/M+1) at hc
  have hcR : ((failures f s H X).card:ℝ) ≤ (k:ℝ)*(((X/M:ℕ):ℝ)+1) := by exact_mod_cast hc
  have hdiv : M*(X/M) ≤ X := by have h := Nat.mod_add_div X M; omega
  have hdivR : (M:ℝ)*((X/M:ℕ):ℝ) ≤ X := by exact_mod_cast hdiv
  have hd : ((X/M:ℕ):ℝ) ≤ (X:ℝ)/(M:ℝ) := by
    apply (le_div_iff₀ hMR).2
    linarith
  rw [←bad_mass H s,←hpow]
  change ((failures f s H X).card:ℝ)/(X:ℝ) ≤ (k:ℝ)/(M:ℝ)+(k:ℝ)/(X:ℝ)
  apply (div_le_iff₀ hXR).2
  have h := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ k by positivity)
  have e : ((k:ℝ)/(M:ℝ)+(k:ℝ)/(X:ℝ))*(X:ℝ)=(k:ℝ)*((X:ℝ)/(M:ℝ))+k := by
    field_simp [ne_of_gt hMR,ne_of_gt hXR] <;> ring
  rw [e]
  linarith

theorem actual_mass_exact_lower (f : ℕ → ℤ) (delta : Delta f) (hf : Injective f) (s : State) (H X : ℕ) (hX : 0 < X) :
    surv absorb H s ≤ ((failures f s H X).card:ℝ)/(X:ℝ)+2*((badWords s H).card:ℝ)/(X:ℝ) := by
  let M : ℕ := 2^H
  let k : ℕ := (badWords s H).card
  have hM : 0 < M := by dsimp [M]; positivity
  have hMR : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have hXR : (0:ℝ) < (X:ℝ) := by exact_mod_cast hX
  have hpow : (M:ℝ)=(2:ℝ)^H := by simp [M]
  have hc := (actual_count_bounds f delta hf s H X).1
  change k*(X/M) ≤ (failures f s H X).card+k at hc
  have hcR : (k:ℝ)*((X/M:ℕ):ℝ) ≤ ((failures f s H X).card:ℝ)+k := by exact_mod_cast hc
  have hdiv : X ≤ M*(X/M+1) := by
    have h := Nat.mod_add_div X M
    have h' := Nat.mod_lt X hM
    rw [Nat.mul_succ]
    omega
  have hdivR : (X:ℝ) ≤ (M:ℝ)*(((X/M:ℕ):ℝ)+1) := by exact_mod_cast hdiv
  have hd : (X:ℝ)/(M:ℝ) ≤ ((X/M:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ hMR).2
    linarith
  have h := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ k by positivity)
  rw [←bad_mass H s,←hpow]
  change (k:ℝ)/(M:ℝ) ≤ ((failures f s H X).card:ℝ)/(X:ℝ)+2*(k:ℝ)/(X:ℝ)
  have h' : (k:ℝ)/(M:ℝ)*(X:ℝ) ≤ ((failures f s H X).card:ℝ)+2*(k:ℝ) := by
    have e : (k:ℝ)/(M:ℝ)*(X:ℝ)=(k:ℝ)*((X:ℝ)/(M:ℝ)) := by ring
    rw [e]
    linarith
  rw [←add_div]
  exact (le_div_iff₀ hXR).2 h'

theorem actual_mass_upper (f : ℕ → ℤ) (delta : Delta f) (s : State) (H X : ℕ) (hX : 0 < X) :
    ((failures f s H X).card:ℝ)/(X:ℝ) ≤ surv absorb H s+(2:ℝ)^H/(X:ℝ) := by
  have hk : ((badWords s H).card:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast bad_card_le s H
  have hp := div_le_div_of_nonneg_right hk (show (0:ℝ) ≤ X by positivity)
  linarith [actual_mass_exact_upper f delta s H X hX]

theorem actual_mass_lower (f : ℕ → ℤ) (delta : Delta f) (hf : Injective f) (s : State) (H X : ℕ) (hX : 0 < X) :
    surv absorb H s ≤ ((failures f s H X).card:ℝ)/(X:ℝ)+2*(2:ℝ)^H/(X:ℝ) := by
  have hk : ((badWords s H).card:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast bad_card_le s H
  have hp := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)) (show (0:ℝ) ≤ X by positivity)
  linarith [actual_mass_exact_lower f delta hf s H X hX]

#print axioms actual_mass_exact_upper
#print axioms actual_mass_exact_lower
#print axioms actual_count_bounds
#print axioms actual_count_upper
end
end CollatzConjecture.SymbolicPreparedFailureMassNow

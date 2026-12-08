import Collatz.Community.Ledger.PostlandingPhaseRetention

namespace CollatzConjecture.PostlandingPhaseRetention

open Finset Function
open scoped BigOperators

theorem card_le_span (S : Finset ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hspan : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → (b : ℝ)-a ≤ D) :
    (S.card : ℝ) ≤ D+1 := by
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have ha : a ∈ S := S.min'_mem hS
    have hb : b ∈ S := S.max'_mem hS
    have hab : a ≤ b := S.min'_le _ hb
    have hsub : S ⊆ Icc a b := by
      intro i hi
      exact mem_Icc.mpr ⟨S.min'_le _ hi, S.le_max' _ hi⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hcast : (S.card : ℝ) ≤ (b : ℝ)+1-a := by
      have hcR : (S.card : ℝ) ≤ (b+1-a : ℕ) := by exact_mod_cast hc
      rw [Nat.cast_sub (by omega : a ≤ b+1), Nat.cast_add, Nat.cast_one] at hcR
      exact hcR
    linarith [hspan a ha b hb hab]
  · have : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    simp [this]
    linarith

theorem inverse_phase_bound {X q a b : ℕ} (hX : 0 < X) (hq : 0 < q)
    (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 2*X) :
    (b : ℝ)-a ≤ (2*X*Real.log 2/(q : ℝ)) * (phase q b-phase q a) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (lt_of_lt_of_le hX ha)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le (lt_of_lt_of_le hX ha) hab)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hbr : (b : ℝ) ≤ 2*X := by exact_mod_cast hb
  have har : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog0 : 0 ≤ Real.log (b : ℝ)-Real.log a := by
    exact sub_nonneg.mpr (Real.log_le_log ha0 har)
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hlog
  have hlog' : (b : ℝ)-a ≤ b*(Real.log (b : ℝ)-Real.log a) := by
    have he : ((b : ℝ)/a)⁻¹ = (a : ℝ)/b := by field_simp
    rw [he] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog hb0.le
    field_simp at hm
    nlinarith
  calc
    _ ≤ b*(Real.log (b : ℝ)-Real.log a) := hlog'
    _ ≤ (2*X : ℝ)*(Real.log (b : ℝ)-Real.log a) :=
      mul_le_mul_of_nonneg_right hbr hlog0
    _ = _ := by unfold phase; field_simp

theorem phase_interval_count {X q : ℕ} (hX : 0 < X) (hq : 0 < q)
    (S : Finset ℕ) {l u : ℝ} (hlu : l ≤ u)
    (hS : ∀ n ∈ S, X ≤ n ∧ n ≤ 2*X ∧ l ≤ phase q n ∧ phase q n ≤ u) :
    (S.card : ℝ) ≤ 2*X*Real.log 2/(q : ℝ)*(u-l)+1 := by
  have hl2 : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
  apply card_le_span S (by positivity)
  intro a ha b hb hab
  apply (inverse_phase_bound hX hq (hS a ha).1 hab (hS b hb).2.1).trans
  exact mul_le_mul_of_nonneg_left
    (by linarith [(hS a ha).2.2.1, (hS b hb).2.2.2]) (by positivity)

theorem phase_shell {X q n : ℕ} (hX : 0 < X) (hn : X ≤ n) (hn2 : n ≤ 2*X) :
    phase q X ≤ phase q n ∧ phase q n ≤ phase q X+q := by
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hnr : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hX hn
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hnR : (X : ℝ) ≤ n := by exact_mod_cast hn
  have hn2R : (n : ℝ) ≤ 2*X := by exact_mod_cast hn2
  constructor
  · unfold phase; gcongr
  · have hl := Real.log_le_log hnr hn2R
    rw [Real.log_mul (by norm_num) hXr.ne'] at hl
    unfold phase
    apply (div_le_iff₀ hl2).mpr
    have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg q)
    field_simp
    nlinarith

theorem phase_cover_count {J : Type*} [DecidableEq J] {X q : ℕ}
    (hX : 0 < X) (hq : 0 < q) (S : Finset ℕ) (keys : Finset J)
    (l u : J → ℝ) (hlu : ∀ k ∈ keys, l k ≤ u k)
    (hS : ∀ n ∈ S, X ≤ n ∧ n ≤ 2*X)
    (hcover : ∀ n ∈ S, ∃ k ∈ keys, l k ≤ phase q n ∧ phase q n ≤ u k) :
    (S.card : ℝ) ≤ ∑ k ∈ keys, (2*X*Real.log 2/(q : ℝ)*(u k-l k)+1) := by
  classical
  let cells (k : J) := S.filter fun n => l k ≤ phase q n ∧ phase q n ≤ u k
  have hsub : S ⊆ keys.biUnion cells := by
    intro n hn
    obtain ⟨k, hk, hnk⟩ := hcover n hn
    exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hn, hnk⟩⟩
  have hc : S.card ≤ ∑ k ∈ keys, (cells k).card :=
    (card_le_card hsub).trans card_biUnion_le
  calc
    (S.card : ℝ) ≤ ∑ k ∈ keys, ((cells k).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := by
      apply sum_le_sum
      intro k hk
      apply phase_interval_count hX hq (cells k) (hlu k hk)
      intro n hn
      have hn' := mem_filter.mp hn
      exact ⟨(hS n hn'.1).1, (hS n hn'.1).2, hn'.2⟩

theorem bad_boundary_count {X q M : ℕ} {E : ℝ}
    (hX : 0 < X) (hq : 0 < q) (hM : 0 < M) (hE : 0 ≤ E)
    (hME : (M : ℝ)*E ≤ 1) (S : Finset ℕ)
    (hS : ∀ n ∈ S, X ≤ n ∧ n ≤ 2*X ∧ ¬Away M E (phase q n)) :
    (S.card : ℝ) ≤ ((M : ℝ)*q+4) * (4*X*Real.log 2*E/q+1) := by
  classical
  let f : ℤ := ⌊(M : ℝ)*phase q X⌋
  let keys : Finset ℤ := Icc (f-1) (f+(M : ℤ)*q+2)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hkcard : (keys.card : ℝ) = (M : ℝ)*q+4 := by
    have hc : (keys.card : ℤ) = (M : ℤ)*q+4 := by
      dsimp [keys]
      calc
        _ = (f+(M : ℤ)*q+2)+1-(f-1) :=
          Int.card_Icc_of_le (f-1) (f+(M : ℤ)*q+2)
            (by have hp : (0 : ℤ) ≤ (M : ℤ)*q := mul_nonneg (by omega) (by omega); omega)
        _ = _ := by ring
    exact_mod_cast hc
  have hcover (n : ℕ) (hn : n ∈ S) :
      ∃ b ∈ keys, (b : ℝ)/M-E ≤ phase q n ∧ phase q n ≤ (b : ℝ)/M+E := by
    have hnot := (hS n hn).2.2
    simp only [Away, not_forall, not_lt] at hnot
    obtain ⟨b, hb⟩ := hnot
    have habs := abs_le.mp hb
    have hph := phase_shell (q := q) hX (hS n hn).1 (hS n hn).2.1
    have hfl : (f : ℝ) ≤ (M : ℝ)*phase q X := Int.floor_le _
    have hfu : (M : ℝ)*phase q X < (f : ℝ)+1 := Int.lt_floor_add_one _
    have hbLo : f-1 ≤ b := by
      have hh := mul_le_mul_of_nonneg_left hph.1 hMr.le
      exact_mod_cast (show (f : ℝ)-1 ≤ b by linarith)
    have hbHi : b ≤ f+(M : ℤ)*q+2 := by
      have hh := mul_le_mul_of_nonneg_left hph.2 hMr.le
      have : (b : ℝ) ≤ (f : ℝ)+(M : ℝ)*q+2 := by nlinarith
      exact_mod_cast this
    refine ⟨b, mem_Icc.mpr ⟨hbLo, hbHi⟩, ?_, ?_⟩
    · have : (b : ℝ)/M ≤ phase q n+E := (div_le_iff₀ hMr).mpr (by nlinarith [habs.1])
      linarith
    · have : phase q n-E ≤ (b : ℝ)/M := (le_div_iff₀ hMr).mpr (by nlinarith [habs.2])
      linarith
  have hc := phase_cover_count hX hq S keys
    (fun b => (b : ℝ)/M-E) (fun b => (b : ℝ)/M+E)
    (fun _ _ => by linarith) (fun n hn => ⟨(hS n hn).1, (hS n hn).2.1⟩) hcover
  calc
    (S.card : ℝ) ≤ ∑ _b ∈ keys, (4*X*Real.log 2*E/(q : ℝ)+1) := by
      convert hc using 1
      apply sum_congr rfl
      intro b _
      ring
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; rw [hkcard]

theorem label_cell_lift {M q n : ℕ} {a : ℤ}
    (he : phaseLabel M q n = (a : ZMod M)) :
    ∃ k : ℤ, ⌊(M : ℝ)*phase q n⌋ = a+(M : ℤ)*k := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp he
  exact ⟨-k, by linear_combination -hk⟩

theorem label_cell_count {X q M : ℕ} (hX : 0 < X) (hq : 0 < q) (hM : 0 < M)
    (a : ℤ) (ha0 : 0 ≤ a) (haM : a < M) (S : Finset ℕ)
    (hS : ∀ n ∈ S, X ≤ n ∧ n ≤ 2*X ∧ phaseLabel M q n = (a : ZMod M)) :
    (S.card : ℝ) ≤ ((q : ℝ)+3)*(2*X*Real.log 2/((q : ℝ)*M)+1) := by
  classical
  let f : ℤ := ⌊phase q X⌋
  let keys : Finset ℤ := Icc (f-1) (f+q+1)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have ha0r : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have haMr : (a : ℝ)+1 ≤ M := by exact_mod_cast (by omega : a+1 ≤ M)
  have hkcard : (keys.card : ℝ) = (q : ℝ)+3 := by
    have hc : (keys.card : ℤ) = (q : ℤ)+3 := by
      dsimp [keys]
      calc
        _ = (f+(q : ℤ)+1)+1-(f-1) :=
          Int.card_Icc_of_le (f-1) (f+(q : ℤ)+1) (by omega)
        _ = _ := by ring
    exact_mod_cast hc
  have hcover (n : ℕ) (hn : n ∈ S) :
      ∃ k ∈ keys, (k : ℝ)+(a : ℝ)/M ≤ phase q n ∧
        phase q n ≤ (k : ℝ)+((a : ℝ)+1)/M := by
    obtain ⟨k, hk⟩ := label_cell_lift (hS n hn).2.2
    have hfl : ((a+(M : ℤ)*k : ℤ) : ℝ) ≤ (M : ℝ)*phase q n := by
      rw [← hk]; exact Int.floor_le _
    have hfu : (M : ℝ)*phase q n < ((a+(M : ℤ)*k : ℤ) : ℝ)+1 := by
      rw [← hk]; exact Int.lt_floor_add_one _
    push_cast at hfl hfu
    have hl : (k : ℝ)+(a : ℝ)/M ≤ phase q n := by
      have : (a : ℝ)/M ≤ phase q n-k := (div_le_iff₀ hMr).mpr (by nlinarith)
      linarith
    have hu : phase q n ≤ (k : ℝ)+((a : ℝ)+1)/M := by
      have : phase q n-k ≤ ((a : ℝ)+1)/M := (le_div_iff₀ hMr).mpr (by nlinarith)
      linarith
    have hph := phase_shell (q := q) hX (hS n hn).1 (hS n hn).2.1
    have hf : (f : ℝ) ≤ phase q X := Int.floor_le _
    have hff : phase q X < (f : ℝ)+1 := Int.lt_floor_add_one _
    have hkl : f-1 ≤ k := by
      have haa : ((a : ℝ)+1)/M ≤ 1 := (div_le_one hMr).mpr haMr
      exact_mod_cast (show (f : ℝ)-1 ≤ k by linarith)
    have hku : k ≤ f+q+1 := by
      have haa : (0 : ℝ) ≤ (a : ℝ)/M := div_nonneg ha0r hMr.le
      have : (k : ℝ) ≤ (f : ℝ)+q+1 := by linarith
      exact_mod_cast this
    exact ⟨k, mem_Icc.mpr ⟨hkl, hku⟩, hl, hu⟩
  have hc := phase_cover_count hX hq S keys
    (fun k => (k : ℝ)+(a : ℝ)/M) (fun k => (k : ℝ)+((a : ℝ)+1)/M)
    (fun _ _ => by
      have ht : (a : ℝ)/M ≤ ((a : ℝ)+1)/M :=
        div_le_div_of_nonneg_right (by linarith) hMr.le
      linarith)
    (fun n hn => ⟨(hS n hn).1, (hS n hn).2.1⟩) hcover
  calc
    (S.card : ℝ) ≤ ∑ _k ∈ keys, (2*X*Real.log 2/((q : ℝ)*M)+1) := by
      convert hc using 1
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; rw [hkcard]

theorem bad_boundary_count_simple {X q M : ℕ} {E : ℝ}
    (hX : 0 < X) (hq : 0 < q) (hM : 0 < M) (hE : 0 ≤ E)
    (hME : (M : ℝ)*E ≤ 1) (S : Finset ℕ)
    (hS : ∀ n ∈ S, X ≤ n ∧ n ≤ 2*X ∧ ¬Away M E (phase q n)) :
    (S.card : ℝ) ≤ 20*X*M*E+(M : ℝ)*q+4 := by
  have hc := bad_boundary_count hX hq hM hE hME S hS
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hmq : (1 : ℝ) ≤ (M : ℝ)*q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (sub_nonneg.mpr hq1)]
  have hl0 : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
  have hl1 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  apply hc.trans
  have hcoeff : ((M : ℝ)*q+4)*(4*Real.log 2)/(q : ℝ) ≤ 20*M := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < q)).mpr
    have ht := mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ (M : ℝ)*q+4)
    nlinarith
  have ht := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ X*E by positivity)
  convert (show ((M : ℝ)*q+4)*(4*Real.log 2)/(q : ℝ)*((X : ℝ)*E)+(M : ℝ)*q+4 ≤
      20*M*((X : ℝ)*E)+(M : ℝ)*q+4 by linarith) using 1 <;> ring

theorem label_cell_count_simple {X q M : ℕ} (hX : 0 < X) (hq : 0 < q) (hM : 0 < M)
    (a : ℤ) (ha0 : 0 ≤ a) (haM : a < M) (S : Finset ℕ)
    (hS : ∀ n ∈ S, X ≤ n ∧ n ≤ 2*X ∧ phaseLabel M q n = (a : ZMod M)) :
    (S.card : ℝ) ≤ 8*(X : ℝ)/M+q+3 := by
  have hc := label_cell_count hX hq hM a ha0 haM S hS
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hl0 : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
  have hl1 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  apply hc.trans
  have hcoeff : ((q : ℝ)+3)*2*Real.log 2/(q : ℝ) ≤ 8 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < q)).mpr
    have ht := mul_le_mul_of_nonneg_left hl1 (show 0 ≤ ((q : ℝ)+3)*2 by positivity)
    nlinarith
  have ht := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ (X : ℝ)/M by positivity)
  convert (show ((q : ℝ)+3)*2*Real.log 2/(q : ℝ)*((X : ℝ)/M)+q+3 ≤
      8*((X : ℝ)/M)+q+3 by linarith) using 1 <;> ring

#print axioms inverse_phase_bound
#print axioms phase_interval_count
#print axioms bad_boundary_count_simple
#print axioms label_cell_count_simple

end CollatzConjecture.PostlandingPhaseRetention

import Mathlib
import Collatz.Community.Ledger.TowerInversePathDecoding

/- Tower inverse-path distortion, unconditional for `D`-start words
(part lean-c2c7cc612417).

On top of `TowerInversePathCore` (conditional bound under
`incSq <= 1/16`) and `TowerInversePathDecoding` (terminal `m`
determines the word), this file proves the distortion bound
`m^2 <= (o+1) * lam^2` for every valid word beginning with `D`,
where `o` is the number of `I` steps.  The ratio `m / lam` is the
product over the `I`-inputs `x` of `1 + 1 / (2x)`; the inputs are
distinct (two equal inputs would give two `D`-start prefixes with
the same terminal `m`, contradicting decoding) and each is at
least `4`; and for distinct naturals `x >= 2`,
`prod (1 + 1/(2x))^2 <= prod x/(x-1) <= o + 1`.

NOT established here: the uniform squared-increment bound
`incSq <= 1/16` itself, any transfer to the fixed-clock exit tree,
noDivergentOrbit or noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.TowerInversePathDistortion

open CollatzConjecture.TowerInversePathCore
open CollatzConjecture.TowerInversePathDecoding

/-- The list of `m`-values at which `I` steps are taken. -/
def inputs : List Step → State → List Nat
  | [], _ => []
  | .D :: w, s => inputs w (stepState .D s)
  | .I :: w, s => s.m :: inputs w (stepState .I s)

theorem inputs_length (w : List Step) (s : State) :
    (inputs w s).length = countI w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    cases a
    · exact ih (s := stepState .D s)
    · simp only [inputs, countI, List.length_cons]
      rw [ih (s := stepState .I s)]

/-- Every input occurs at a prefix followed by an `I` step. -/
theorem mem_inputs {w : List Step} {s : State} {x : Nat}
    (hv : Valid w s) (hx : x ∈ inputs w s) :
    ∃ q r, w = q ++ .I :: r ∧ Valid q s ∧ (run q s).m = x := by
  induction w generalizing s with
  | nil => simp [inputs] at hx
  | cons a w ih =>
    cases a
    · obtain ⟨q, r, hw, hvq, hm⟩ := ih (s := stepState .D s) hv hx
      exact ⟨.D :: q, r, by rw [hw]; rfl, hvq, hm⟩
    · obtain ⟨hmod, hv'⟩ := hv
      simp only [inputs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨[], w, rfl, trivial, rfl⟩
      · obtain ⟨q, r, hw, hvq, hm⟩ := ih (s := stepState .I s) hv' hx
        exact ⟨.I :: q, r, by rw [hw]; rfl, ⟨hmod, hvq⟩, hm⟩

/-- Inputs along a continuation of a `D`-start prefix are distinct:
a repeated input would give two `D`-start prefixes with the same
terminal `m`, contradicting list decoding. -/
theorem inputs_nodup_aux :
    ∀ (w : List Step) (P : List Step),
      (∃ P', P = .D :: P') → Valid (P ++ w) start →
      (inputs w (run P start)).Nodup := by
  intro w
  induction w with
  | nil => intro P _ _; simp [inputs]
  | cons a w ih =>
    intro P hP hv
    cases a
    · have hrun : run (P ++ [.D]) start
          = stepState .D (run P start) := by
        rw [run_append]; rfl
      have hv' : Valid ((P ++ [.D]) ++ w) start := by
        rw [List.append_assoc]
        exact hv
      have hP' : ∃ P', P ++ [.D] = .D :: P' := by
        obtain ⟨P', rfl⟩ := hP
        exact ⟨P' ++ [.D], by simp⟩
      have := ih (P ++ [.D]) hP' hv'
      rwa [hrun] at this
    · obtain ⟨hmod, hv'⟩ : Valid (.I :: w) (run P start) := by
        have := (valid_append (w₁ := P) (w₂ := .I :: w)).mp hv
        exact this.2
      have hrun : run (P ++ [.I]) start
          = stepState .I (run P start) := by
        rw [run_append]; rfl
      have hv'' : Valid ((P ++ [.I]) ++ w) start := by
        have h : (P ++ [.I]) ++ w = P ++ .I :: w := by
          rw [List.append_assoc]; rfl
        rwa [h]
      have hP' : ∃ P', P ++ [.I] = .D :: P' := by
        obtain ⟨P', rfl⟩ := hP
        exact ⟨P' ++ [.I], by simp⟩
      have htail : (inputs w (stepState .I (run P start))).Nodup := by
        have := ih (P ++ [.I]) hP' hv''
        rwa [hrun] at this
      simp only [inputs]
      rw [List.nodup_cons]
      refine ⟨?_, htail⟩
      intro hmem
      obtain ⟨q, r, hw, hvq, hm⟩ := mem_inputs hv' hmem
      -- `P` and `P ++ .I :: q` are `D`-start prefixes with the
      -- same terminal `m`.
      obtain ⟨P', hPeq⟩ := hP
      have hvalidP : Valid P start :=
        ((valid_append (w₁ := P) (w₂ := .I :: w)).mp hv).1
      have hvalidPq : Valid (P ++ .I :: q) start := by
        have h1 : Valid (P ++ (.I :: q) ++ (.I :: r)) start := by
          have h2 : P ++ (.I :: q) ++ (.I :: r) = P ++ .I :: w := by
            rw [hw]; simp [List.append_assoc]
          rwa [h2]
        exact ((valid_append (w₁ := P ++ .I :: q)
          (w₂ := .I :: r)).mp h1).1
      have hterm : (run (P ++ .I :: q) start).m = (run P start).m := by
        rw [run_append]
        have h3 : run (.I :: q) (run P start)
            = run q (stepState .I (run P start)) := rfl
        rw [h3, hm]
      have hPq : P ++ .I :: q = .D :: (P' ++ .I :: q) := by
        rw [hPeq]; simp [List.append_assoc]
      have hvalid1 : Valid (.D :: P') start := hPeq ▸ hvalidP
      have hvalid2 : Valid (.D :: (P' ++ .I :: q)) start :=
        hPq ▸ hvalidPq
      have hterm' : (run (.D :: (P' ++ .I :: q)) start).m
          = (run (.D :: P') start).m := by
        rw [← hPq, ← hPeq]; exact hterm
      have heq := word_eq_of_terminal_eq hvalid2 hvalid1 hterm'
      have hlen := congrArg List.length heq
      simp [List.length_append] at hlen

theorem inputs_nodup {w : List Step} (hv : Valid (.D :: w) start) :
    (inputs (.D :: w) start).Nodup := by
  have h := inputs_nodup_aux w [.D] ⟨[], rfl⟩ (by simpa using hv)
  have hrun : run [.D] start = stepState .D start := rfl
  rw [hrun] at h
  exact h

/-- Every input of a `D`-start word is at least `4`: it exceeds `1`
and is `1 mod 3`. -/
theorem inputs_ge_four {w : List Step} (hv : Valid (.D :: w) start)
    {x : Nat} (hx : x ∈ inputs (.D :: w) start) : 4 ≤ x := by
  obtain ⟨q, r, hw, hvq, hm⟩ := mem_inputs hv hx
  have hmod : (run q start).m % 3 = 1 := by
    have h1 : Valid (q ++ .I :: r) start := hw ▸ hv
    have h2 := ((valid_append (w₁ := q) (w₂ := .I :: r)).mp h1).2
    exact h2.1
  have hgt : 1 < (run q start).m := by
    cases q with
    | nil => exfalso; simp at hw
    | cons b q' =>
      cases b
      · exact m_gt_one_of_D_start hvq
      · exfalso; simp at hw
  omega

/-- The terminal ratio is the initial ratio times the product of
`1 + 1 / (2x)` over the `I`-inputs. -/
theorem ratio_eq_prod_inputs {w : List Step} {s : State}
    (hv : Valid w s) (hlam : 0 < s.lam) (hm : 0 < s.m) :
    ((run w s).m : Rat) / (run w s).lam
      = ((s.m : Rat) / s.lam)
        * ((inputs w s).map fun x : Nat => (1 + 1 / (2 * (x : Rat)) : Rat)).prod := by
  induction w generalizing s with
  | nil => simp [run, inputs]
  | cons a w ih =>
    cases a
    · have hstep : 0 < (stepState .D s).lam := by
        simp only [stepState]; linarith
      have hmstep : 0 < (stepState .D s).m := by
        simp only [stepState]; omega
      have := ih (s := stepState .D s) hv hstep hmstep
      simp only [run, inputs] at this ⊢
      rw [this]
      simp only [stepState]
      push_cast
      field_simp
    · obtain ⟨hmod, hv'⟩ := hv
      have hstep : 0 < (stepState .I s).lam := by
        simp only [stepState]; linarith
      have hmstep : 0 < (stepState .I s).m := by
        simp only [stepState]
        apply Nat.div_pos <;> omega
      have := ih (s := stepState .I s) hv' hstep hmstep
      simp only [run, inputs, List.map_cons, List.prod_cons] at this ⊢
      rw [this]
      have h3 : 3 * ((2 * s.m + 1) / 3) = 2 * s.m + 1 := by omega
      have hm' : (((2 * s.m + 1) / 3 : Nat) : Rat)
          = (2 * (s.m : Rat) + 1) / 3 := by
        have hcast := congrArg (fun n : Nat => (n : Rat)) h3
        push_cast at hcast
        linarith
      simp only [stepState]
      rw [hm']
      have hmR : (0 : Rat) < s.m := by exact_mod_cast hm
      field_simp

/-- For `x >= 2`, `(1 + 1/(2x))^2 <= x / (x - 1)`. -/
theorem factor_sq_le {x : Nat} (hx : 2 ≤ x) :
    (1 + 1 / (2 * (x : Rat))) ^ 2 ≤ (x : Rat) / ((x : Rat) - 1) := by
  have hxR : (2 : Rat) ≤ x := by exact_mod_cast hx
  rw [le_div_iff₀ (by linarith : (0 : Rat) < (x : Rat) - 1)]
  have h1 : (1 + 1 / (2 * (x : Rat))) ^ 2
      = (2 * (x : Rat) + 1) ^ 2 / (4 * (x : Rat) ^ 2) := by
    field_simp
    ring
  rw [h1, div_mul_eq_mul_div, div_le_iff₀ (by positivity :
    (0 : Rat) < 4 * (x : Rat) ^ 2)]
  nlinarith [hxR, sq_nonneg ((x : Rat) - 2)]

/-- For a finset of naturals `>= 2`, the product of `x / (x - 1)`
is at most `card + 1`: remove the maximum, which is at least
`card + 1`. -/
theorem prod_div_sub_one_le :
    ∀ (n : Nat) (S : Finset Nat), S.card = n →
      (∀ x ∈ S, 2 ≤ x) →
      ∏ x ∈ S, (x : Rat) / ((x : Rat) - 1) ≤ (S.card : Rat) + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hge
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · set M := S.max' hne with hM
      have hMmem : M ∈ S := S.max'_mem hne
      have hMge : 2 ≤ M := hge M hMmem
      have hcardle : S.card ≤ M - 1 := by
        have hsub : S ⊆ Finset.Icc 2 M := by
          intro x hx
          simp only [Finset.mem_Icc]
          exact ⟨hge x hx, S.le_max' x hx⟩
        have := Finset.card_le_card hsub
        rwa [Nat.card_Icc] at this
      have hMcard : S.card + 1 ≤ M := by omega
      have herase : (S.erase M).card = S.card - 1 :=
        Finset.card_erase_of_mem hMmem
      have hcardposNat : 0 < S.card := Finset.card_pos.mpr hne
      have hprod := ih (S.erase M).card (by omega) (S.erase M) rfl
        (fun x hx => hge x (Finset.mem_of_mem_erase hx))
      rw [herase] at hprod
      have hsplit : ∏ x ∈ S, (x : Rat) / ((x : Rat) - 1)
          = ((M : Rat) / ((M : Rat) - 1))
            * ∏ x ∈ S.erase M, (x : Rat) / ((x : Rat) - 1) := by
        rw [← Finset.mul_prod_erase S _ hMmem]
      rw [hsplit]
      have hMR : (2 : Rat) ≤ M := by exact_mod_cast hMge
      have hcardR : (S.card : Rat) + 1 ≤ M := by
        exact_mod_cast hMcard
      have hcardpos : (1 : Rat) ≤ S.card := by
        have : 0 < S.card := Finset.card_pos.mpr hne
        exact_mod_cast this
      have hfactor : (0 : Rat) ≤ (M : Rat) / ((M : Rat) - 1) :=
        div_nonneg (by positivity) (by linarith [hMR])
      have hbound : ((M : Rat) / ((M : Rat) - 1))
            * ∏ x ∈ S.erase M, (x : Rat) / ((x : Rat) - 1)
          ≤ ((M : Rat) / ((M : Rat) - 1)) * (S.card : Rat) := by
        apply mul_le_mul_of_nonneg_left _ hfactor
        have hcast : ((S.card - 1 : Nat) : Rat) + 1 = (S.card : Rat) := by
          have : 0 < S.card := Finset.card_pos.mpr hne
          rw [Nat.cast_sub (by omega : 1 ≤ S.card)]
          norm_num
        rwa [hcast] at hprod
      refine le_trans hbound ?_
      rw [div_mul_eq_mul_div,
        div_le_iff₀ (by linarith : (0 : Rat) < (M : Rat) - 1)]
      nlinarith [hcardR, hcardpos]

/-- Squaring a mapped product. -/
theorem prod_map_sq (l : List Nat) (f : Nat → Rat) :
    ((l.map f).prod) ^ 2 = (l.map fun x => (f x) ^ 2).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih]
    ring

/-- Monotonicity of mapped products over `Rat`. -/
theorem prod_map_le_prod_map (l : List Nat) (f g : Nat → Rat)
    (h0 : ∀ x ∈ l, 0 ≤ f x) (h1 : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have h0' : ∀ x ∈ l, 0 ≤ f x :=
      fun x hx => h0 x (List.mem_cons_of_mem a hx)
    have h1' : ∀ x ∈ l, f x ≤ g x :=
      fun x hx => h1 x (List.mem_cons_of_mem a hx)
    have hprodnn : 0 ≤ (l.map f).prod := by
      apply List.prod_nonneg
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact h0' x hx
    exact mul_le_mul (h1 a (by simp)) (ih h0' h1')
      hprodnn (le_trans (h0 a (by simp))
        (h1 a (by simp)))

/-- Mapped product over a nodup list equals the finset product. -/
theorem prod_map_toFinset_of_nodup (l : List Nat) (f : Nat → Rat)
    (hl : l.Nodup) :
    (l.map f).prod = ∏ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by
        simp only [List.mem_toFinset]
        exact hl.1), ih hl.2]

/-- Unconditional distortion bound for valid `D`-start words:
`m^2 <= (o + 1) * lam^2` at the terminal state, where `o` counts
the `I` steps. -/
theorem distortion_D_start {w : List Step}
    (hv : Valid (.D :: w) start) :
    ((run (.D :: w) start).m : Rat) ^ 2
      ≤ ((countI (.D :: w) : Rat) + 1)
        * (run (.D :: w) start).lam ^ 2 := by
  set W := Step.D :: w with hW
  have hlam : 0 < (run W start).lam := lam_pos (by norm_num [start])
  have hratio := ratio_eq_prod_inputs (w := W) (s := start) hv
    (by norm_num [start]) (by norm_num [start])
  have hstart : ((start.m : Rat) / start.lam) = 1 := by
    norm_num [start]
  rw [hstart, one_mul] at hratio
  -- square both sides and bound the product
  have hprod_sq : (((inputs W start).map
        fun x : Nat => (1 + 1 / (2 * (x : Rat)) : Rat)).prod) ^ 2
      ≤ (countI W : Rat) + 1 := by
    have hsq : (((inputs W start).map
          fun x : Nat => (1 + 1 / (2 * (x : Rat)) : Rat)).prod) ^ 2
        = ((inputs W start).map
          fun x : Nat => ((1 + 1 / (2 * (x : Rat))) ^ 2 : Rat)).prod := by
      exact prod_map_sq _ _
    rw [hsq]
    have hle1 : ((inputs W start).map
          fun x : Nat => ((1 + 1 / (2 * (x : Rat))) ^ 2 : Rat)).prod
        ≤ ((inputs W start).map
          fun x : Nat => ((x : Rat) / ((x : Rat) - 1) : Rat)).prod := by
      apply prod_map_le_prod_map
      · intro x hx
        positivity
      · intro x hx
        exact factor_sq_le (by
          have := inputs_ge_four hv hx
          omega)
    refine le_trans hle1 ?_
    have hnodup := inputs_nodup hv
    have hfinset : ((inputs W start).map
          fun x : Nat => ((x : Rat) / ((x : Rat) - 1) : Rat)).prod
        = ∏ x ∈ (inputs W start).toFinset,
          (x : Rat) / ((x : Rat) - 1) := by
      exact prod_map_toFinset_of_nodup _ _ hnodup
    rw [hfinset]
    have hbound := prod_div_sub_one_le (inputs W start).toFinset.card
      (inputs W start).toFinset rfl (fun x hx => by
        simp only [List.mem_toFinset] at hx
        have := inputs_ge_four hv hx
        omega)
    refine le_trans hbound ?_
    have hcard : (inputs W start).toFinset.card = countI W := by
      rw [List.toFinset_card_of_nodup hnodup, inputs_length]
    rw [hcard]
  have hm : ((run W start).m : Rat)
      = ((inputs W start).map
          fun x : Nat => (1 + 1 / (2 * (x : Rat)) : Rat)).prod
        * (run W start).lam := by
    have hr : ((run W start).m : Rat) / (run W start).lam
        = ((inputs W start).map
          fun x : Nat => (1 + 1 / (2 * (x : Rat)) : Rat)).prod := hratio
    exact (div_eq_iff hlam.ne').mp hr
  rw [hm]
  have hlam2 : (0 : Rat) ≤ (run W start).lam ^ 2 := sq_nonneg _
  calc (((inputs W start).map
          fun x : Nat => (1 + 1 / (2 * (x : Rat)) : Rat)).prod
        * (run W start).lam) ^ 2
      = (((inputs W start).map
          fun x : Nat => (1 + 1 / (2 * (x : Rat)) : Rat)).prod) ^ 2
        * (run W start).lam ^ 2 := by ring
    _ ≤ ((countI W : Rat) + 1) * (run W start).lam ^ 2 :=
        mul_le_mul_of_nonneg_right hprod_sq hlam2

/-- The empty word also satisfies the bound, trivially. -/
theorem distortion_empty :
    ((run ([] : List Step) start).m : Rat) ^ 2
      ≤ ((countI ([] : List Step) : Rat) + 1)
        * (run ([] : List Step) start).lam ^ 2 := by
  norm_num [run, countI, start]

#print axioms inputs_nodup
#print axioms distortion_D_start

end CollatzConjecture.TowerInversePathDistortion

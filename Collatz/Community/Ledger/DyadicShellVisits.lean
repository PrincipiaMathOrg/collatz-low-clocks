import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Ledger.SignedShortcutClock
import Mathlib.Algebra.Polynomial.Coeff

/-! # Exact binomial bound for visits to a dyadic shell

Counting all clocks below each cutoff makes the shift by `h` an injection into
the full lower clock set. This is the shell bound in Principia note n-d9a4cefad5.
-/

namespace CollatzConjecture.DyadicShellVisits

open Function Finset

private theorem oddCount_fiber_card (h o : ℕ) :
    ((range (2 ^ h)).filter fun z => shortcutOddCount h z = o).card = Nat.choose h o := by
  exact
    have hm : (∑ z ∈ range (2 ^ h), (Polynomial.X : Polynomial ℕ) ^ shortcutOddCount h z) =
        (1 + Polynomial.X) ^ h := by
      simpa only [Nat.mul_one, one_nsmul] using
        sum_shortcutOddCount_pow_dyadic (Polynomial.X : Polynomial ℕ) h 1
    have he (z : ℕ) : (o = shortcutOddCount h z) ↔ (shortcutOddCount h z = o) := eq_comm
    by simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, he, sum_boole,
      Polynomial.coeff_one_add_X_pow, Nat.cast_id] using
        congrArg (fun p : Polynomial ℕ => p.coeff o) hm

private theorem tail_card (h : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (2 ^ h)).filter fun z => P (shortcutOddCount h z)).card =
      ∑ o ∈ range (h + 1), if P o then Nat.choose h o else 0 := by
  exact
    let R := (range (h + 1)).filter P
    have hm (z : ℕ) : shortcutOddCount h z ∈ R ↔ P (shortcutOddCount h z) := by
      simp only [R, mem_filter, mem_range, Nat.lt_succ_iff, shortcutOddCount_le, true_and]
    calc
      _ = ∑ o ∈ R, ((range (2 ^ h)).filter fun z => shortcutOddCount h z = o).card := by
        simpa only [hm] using
          (sum_card_fiberwise_eq_card_filter (range (2 ^ h)) R (shortcutOddCount h)).symm
      _ = _ := by simp only [R, oddCount_fiber_card, sum_filter]

private theorem exceptional_of_shift {h z : ℕ} (hh : 1 ≤ h) (hz : z ≤ 2 ^ h)
    (hshift : 2 ^ (h - 1) < shortcutStep^[h] z) :
    2 ^ (2 * h - 1) < 2 ^ h * 3 ^ shortcutOddCount h z + 3 ^ h := by
  calc
    2 ^ (2 * h - 1) = 2 ^ h * 2 ^ (h - 1) := by
      rw [show 2 * h - 1 = h + (h - 1) by omega, pow_add]
    _ < 2 ^ h * (shortcutStep^[h] z + 1) :=
      Nat.mul_lt_mul_of_pos_left (hshift.trans (Nat.lt_succ_self _)) (by positivity)
    _ ≤ 3 ^ shortcutOddCount h z * z + 3 ^ h := by
      simpa only [shortcutSlope_eq_three_pow] using (shortcutIterate_add_one_bounds h z).2
    _ ≤ 2 ^ h * 3 ^ shortcutOddCount h z + 3 ^ h := by
      simpa only [Nat.mul_comm] using Nat.add_le_add_right (Nat.mul_le_mul_left
        (3 ^ shortcutOddCount h z) hz) (3 ^ h)

/-- Every finite set of visits of a positive unbounded orbit to the shell
`(2^(h-1), 2^h]` is bounded in size by the indicated exact binomial tail. -/
theorem unbounded_shell_time_set_card_le {n h : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) (hh : 1 ≤ h) (S : Finset ℕ)
    (hS : ∀ t ∈ S, 2 ^ (h - 1) < shortcutStep^[t] n ∧ shortcutStep^[t] n ≤ 2 ^ h) :
    S.card ≤ ∑ o ∈ range (h + 1),
      if 2 ^ (2 * h - 1) < 2 ^ h * 3 ^ o + 3 ^ h then Nat.choose h o else 0 := by
  exact
    let x := fun t : ℕ => shortcutStep^[t] n
    have hx : Injective x := injective_shortcutIterates_of_hasUnboundedOrbit hu
    have xpos (t : ℕ) : 0 < x t :=
      let ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t n
      show 0 < shortcutStep^[t] n from hi ▸ iterate_collatzStep_pos hn i
    let L : ℕ := 2 ^ (h - 1)
    let H : ℕ := 2 ^ h
    let F (M : ℕ) := (Set.Finite.preimage hx.injOn (Set.finite_Iic M)).toFinset
    have mem_F {M t : ℕ} : t ∈ F M ↔ x t ≤ M := Set.Finite.mem_toFinset _
    let Good := (F H).filter fun t => x (h + t) ≤ L
    let Bad := (F H).filter fun t => ¬ x (h + t) ≤ L
    have hGood : Good.card ≤ (F L).card :=
      card_le_card_of_injOn (fun t => h + t)
        (fun _ ht => mem_F.mpr (mem_filter.mp ht).2)
        (fun _ _ _ _ he => Nat.add_left_cancel he)
    let P (o : ℕ) := 2 ^ (2 * h - 1) < 2 ^ h * 3 ^ o + 3 ^ h
    letI : DecidablePred P := fun _ => Nat.decLt _ _
    let W := (range H).filter fun z => P (shortcutOddCount h z)
    have mod_endpoint (a : ℕ) (ha : a ≤ H) : a % H = if a = H then 0 else a :=
      if he : a = H then by simp [he]
      else (Nat.mod_eq_of_lt (lt_of_le_of_ne ha he)).trans (ite_eq_right he).symm
    have hBad : Bad.card ≤ W.card :=
      card_le_card_of_injOn (fun t => x t % H)
        (fun t ht =>
          have hle : x t ≤ H := mem_F.mp (mem_filter.mp ht).1
          have hshift : L < shortcutStep^[h] (x t) :=
            iterate_add_apply shortcutStep h t n ▸ Nat.lt_of_not_ge (mem_filter.mp ht).2
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
            by simpa only [H, shortcutOddCount_mod_pow] using exceptional_of_shift hh hle hshift⟩)
        (fun i hi j hj he =>
          have hile : x i ≤ H := mem_F.mp (mem_filter.mp hi).1
          have hjle : x j ≤ H := mem_F.mp (mem_filter.mp hj).1
          have hpi := xpos i
          have hpj := xpos j
          have hm := (mod_endpoint _ hile).symm.trans (he.trans (mod_endpoint _ hjle))
          hx (by split at hm <;> split at hm <;> omega))
    have hSubset : S ⊆ (F H).filter (fun t => ¬ x t ≤ L) := fun t ht =>
      mem_filter.mpr ⟨mem_F.mpr (hS t ht).2, not_le_of_gt (hS t ht).1⟩
    have hLow : (F H).filter (fun t => x t ≤ L) = F L :=
      ext fun t => by
        have hLH : L ≤ H := Nat.pow_le_pow_right (by decide) (Nat.sub_le h 1)
        simpa only [mem_filter, mem_F] using
          (and_iff_right_of_imp (fun (ht : x t ≤ L) => ht.trans hLH))
    have hShell : (F L).card + ((F H).filter fun t => ¬ x t ≤ L).card = (F H).card := by
      simpa only [hLow] using card_filter_add_card_filter_not (s := F H) (fun t => x t ≤ L)
    have hParts : Good.card + Bad.card = (F H).card :=
      card_filter_add_card_filter_not _
    have hShellSubset := card_le_card hSubset
    calc
      S.card ≤ W.card := by omega
      _ = _ := tail_card h P

#print axioms unbounded_shell_time_set_card_le

end CollatzConjecture.DyadicShellVisits

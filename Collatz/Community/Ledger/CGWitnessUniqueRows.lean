import Collatz.Community.Ledger.CGWitnessOwnerRows

/-! Helper-progression disjointness and the resulting local form of
witness-owner uniqueness for the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba). The seven helper progressions
`cA, ..., cG` are pairwise disjoint: their residues modulo `2 ^ 61`
are distinct except for rows E/F, which are separated modulo their
common slope. Each progression is injective. Hence, at a helper on
one row, the full `WitnessOwnerUnique` hypothesis is equivalent to
that row's clause alone; on rows A/B this is equivalent to there
being no witness-shaped owner, and on rows C-G to: if the row owner
is Paid then there is no witness-shaped owner, and in any case
witness-shaped owners are subsingleton. Whether
`WitnessOwnerUnique` itself holds, the necessity projection over all
71 forms, and the full two iff statements remain open; no claim that
an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGWitnessUniqueRows
open CGTerminalWitnessUnique (WitnessOwner WitnessOwnerUnique)

theorem cA_eq (t : ℕ) : CGSixRowPriceIff.cA t = 2822829137908103756485522 + 33086326895807437643710464 * t := by
  show 2290970644338283410 + 2 ^ 61 * (1224206 + 14348907 * t) = 2822829137908103756485522 + 33086326895807437643710464 * t
  ring

theorem cA_mod61 (t : ℕ) : CGSixRowPriceIff.cA t % 2 ^ 61 = 2290970644338283410 := by
  have e : CGSixRowPriceIff.cA t = 2290970644338283410 + 2 ^ 61 * (1224206 + 14348907 * t) := by
    show 2290970644338283410 + 2 ^ 61 * (1224206 + 14348907 * t) =
      2290970644338283410 + 2 ^ 61 * (1224206 + 14348907 * t)
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem cA_inj : Function.Injective CGSixRowPriceIff.cA := by
  intro t s h
  rw [cA_eq, cA_eq] at h
  exact Nat.mul_left_cancel (by norm_num : 0 < 33086326895807437643710464)
    (Nat.add_left_cancel h)

theorem cB_eq (t : ℕ) : CGSixRowPriceIff.cB t = 655265005028472685988242 + 2178523581616950626746368 * t := by
  show 36655530309412587922 + 2 ^ 65 * (17760 + 59049 * t) = 655265005028472685988242 + 2178523581616950626746368 * t
  ring

theorem cB_mod61 (t : ℕ) : CGSixRowPriceIff.cB t % 2 ^ 61 = 2067885171207178642 := by
  have e : CGSixRowPriceIff.cB t = 2067885171207178642 + 2 ^ 61 * (284175 + 944784 * t) := by
    show 36655530309412587922 + 2 ^ 65 * (17760 + 59049 * t) =
      2067885171207178642 + 2 ^ 61 * (284175 + 944784 * t)
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem cB_inj : Function.Injective CGSixRowPriceIff.cB := by
  intro t s h
  rw [cB_eq, cB_eq] at h
  exact Nat.mul_left_cancel (by norm_num : 0 < 2178523581616950626746368)
    (Nat.add_left_cancel h)

theorem cC_eq (t : ℕ) : CGRowArithmetic.cC t = 1140223319150869693947587986 + 1588143690998757006898102272 * t := by
  show 36655530309412597138 + 2 ^ 65 * (30905814 + 43046721 * t) = 1140223319150869693947587986 + 1588143690998757006898102272 * t
  ring

theorem cC_mod61 (t : ℕ) : CGRowArithmetic.cC t % 2 ^ 61 = 2067885171207187858 := by
  have e : CGRowArithmetic.cC t = 2067885171207187858 + 2 ^ 61 * (494493039 + 688747536 * t) := by
    show 36655530309412597138 + 2 ^ 65 * (30905814 + 43046721 * t) =
      2067885171207187858 + 2 ^ 61 * (494493039 + 688747536 * t)
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem cC_inj : Function.Injective CGRowArithmetic.cC := by
  intro t s h
  rw [cC_eq, cC_eq] at h
  exact Nat.mul_left_cancel (by norm_num : 0 < 1588143690998757006898102272)
    (Nat.add_left_cancel h)

theorem cD_eq (t : ℕ) : CGRowArithmetic.cD t = 69164716454657899979324283730 + 85759759313932878372497522688 * t := by
  show 73311060618825194322 + 2 ^ 66 * (937356697 + 1162261467 * t) = 69164716454657899979324283730 + 85759759313932878372497522688 * t
  ring

theorem cD_mod61 (t : ℕ) : CGRowArithmetic.cD t % 2 ^ 61 = 1829927333200681810 := by
  have e : CGRowArithmetic.cD t = 1829927333200681810 + 2 ^ 61 * (29995414335 + 37192366944 * t) := by
    show 73311060618825194322 + 2 ^ 66 * (937356697 + 1162261467 * t) =
      1829927333200681810 + 2 ^ 61 * (29995414335 + 37192366944 * t)
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem cD_inj : Function.Injective CGRowArithmetic.cD := by
  intro t s h
  rw [cD_eq, cD_eq] at h
  exact Nat.mul_left_cancel (by norm_num : 0 < 85759759313932878372497522688)
    (Nat.add_left_cancel h)

theorem cE_eq (t : ℕ) : CGRowArithmetic.cE t = 7551056391457746488517010 + 7745861623526935561764864 * t := by
  show 1172976969901203120530 + 2 ^ 70 * (6395 + 6561 * t) = 7551056391457746488517010 + 7745861623526935561764864 * t
  ring

theorem cE_mod61 (t : ℕ) : CGRowArithmetic.cE t % 2 ^ 61 = 1608721220646592914 := by
  have e : CGRowArithmetic.cE t = 1608721220646592914 + 2 ^ 61 * (3274748 + 3359232 * t) := by
    show 1172976969901203120530 + 2 ^ 70 * (6395 + 6561 * t) =
      1608721220646592914 + 2 ^ 61 * (3274748 + 3359232 * t)
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem cE_inj : Function.Injective CGRowArithmetic.cE := by
  intro t s h
  rw [cE_eq, cE_eq] at h
  exact Nat.mul_left_cancel (by norm_num : 0 < 7745861623526935561764864)
    (Nat.add_left_cancel h)

theorem cF_eq (t : ℕ) : CGRowArithmetic.cF t = 2387148642439789447340434 + 7745861623526935561764864 * t := by
  show 1172976969901203120530 + 2 ^ 70 * (2021 + 6561 * t) = 2387148642439789447340434 + 7745861623526935561764864 * t
  ring

theorem cF_mod61 (t : ℕ) : CGRowArithmetic.cF t % 2 ^ 61 = 1608721220646592914 := by
  have e : CGRowArithmetic.cF t = 1608721220646592914 + 2 ^ 61 * (1035260 + 3359232 * t) := by
    show 1172976969901203120530 + 2 ^ 70 * (2021 + 6561 * t) =
      1608721220646592914 + 2 ^ 61 * (1035260 + 3359232 * t)
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem cF_inj : Function.Injective CGRowArithmetic.cF := by
  intro t s h
  rw [cF_eq, cF_eq] at h
  exact Nat.mul_left_cancel (by norm_num : 0 < 7745861623526935561764864)
    (Nat.add_left_cancel h)

theorem cG_eq (t : ℕ) : CGRowArithmetic.cG t = 18782963436734635434534221560210 + 24698810682412668971279286534144 * t := by
  show 2345953939802405648786 + 2 ^ 71 * (7954894438 + 10460353203 * t) = 18782963436734635434534221560210 + 24698810682412668971279286534144 * t
  ring

theorem cG_mod61 (t : ℕ) : CGRowArithmetic.cG t % 2 ^ 61 = 911599432078899602 := by
  have e : CGRowArithmetic.cG t = 911599432078899602 + 2 ^ 61 * (8145811905529 + 10711401679872 * t) := by
    show 2345953939802405648786 + 2 ^ 71 * (7954894438 + 10460353203 * t) =
      911599432078899602 + 2 ^ 61 * (8145811905529 + 10711401679872 * t)
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem cG_inj : Function.Injective CGRowArithmetic.cG := by
  intro t s h
  rw [cG_eq, cG_eq] at h
  exact Nat.mul_left_cancel (by norm_num : 0 < 24698810682412668971279286534144)
    (Nat.add_left_cancel h)

theorem cE_mod_slope (t : ℕ) :
    CGRowArithmetic.cE t % 7745861623526935561764864 = 7551056391457746488517010 := by
  rw [cE_eq, Nat.add_mul_mod_self_left]

theorem cF_mod_slope (t : ℕ) :
    CGRowArithmetic.cF t % 7745861623526935561764864 = 2387148642439789447340434 := by
  rw [cF_eq, Nat.add_mul_mod_self_left]

theorem cA_ne_cB (t s : ℕ) : CGSixRowPriceIff.cA t ≠ CGSixRowPriceIff.cB s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cA_mod61, cB_mod61] at hm
  norm_num at hm

theorem cA_ne_cC (t s : ℕ) : CGSixRowPriceIff.cA t ≠ CGRowArithmetic.cC s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cA_mod61, cC_mod61] at hm
  norm_num at hm

theorem cA_ne_cD (t s : ℕ) : CGSixRowPriceIff.cA t ≠ CGRowArithmetic.cD s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cA_mod61, cD_mod61] at hm
  norm_num at hm

theorem cA_ne_cE (t s : ℕ) : CGSixRowPriceIff.cA t ≠ CGRowArithmetic.cE s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cA_mod61, cE_mod61] at hm
  norm_num at hm

theorem cA_ne_cF (t s : ℕ) : CGSixRowPriceIff.cA t ≠ CGRowArithmetic.cF s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cA_mod61, cF_mod61] at hm
  norm_num at hm

theorem cA_ne_cG (t s : ℕ) : CGSixRowPriceIff.cA t ≠ CGRowArithmetic.cG s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cA_mod61, cG_mod61] at hm
  norm_num at hm

theorem cB_ne_cC (t s : ℕ) : CGSixRowPriceIff.cB t ≠ CGRowArithmetic.cC s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cB_mod61, cC_mod61] at hm
  norm_num at hm

theorem cB_ne_cD (t s : ℕ) : CGSixRowPriceIff.cB t ≠ CGRowArithmetic.cD s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cB_mod61, cD_mod61] at hm
  norm_num at hm

theorem cB_ne_cE (t s : ℕ) : CGSixRowPriceIff.cB t ≠ CGRowArithmetic.cE s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cB_mod61, cE_mod61] at hm
  norm_num at hm

theorem cB_ne_cF (t s : ℕ) : CGSixRowPriceIff.cB t ≠ CGRowArithmetic.cF s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cB_mod61, cF_mod61] at hm
  norm_num at hm

theorem cB_ne_cG (t s : ℕ) : CGSixRowPriceIff.cB t ≠ CGRowArithmetic.cG s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cB_mod61, cG_mod61] at hm
  norm_num at hm

theorem cC_ne_cD (t s : ℕ) : CGRowArithmetic.cC t ≠ CGRowArithmetic.cD s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cC_mod61, cD_mod61] at hm
  norm_num at hm

theorem cC_ne_cE (t s : ℕ) : CGRowArithmetic.cC t ≠ CGRowArithmetic.cE s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cC_mod61, cE_mod61] at hm
  norm_num at hm

theorem cC_ne_cF (t s : ℕ) : CGRowArithmetic.cC t ≠ CGRowArithmetic.cF s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cC_mod61, cF_mod61] at hm
  norm_num at hm

theorem cC_ne_cG (t s : ℕ) : CGRowArithmetic.cC t ≠ CGRowArithmetic.cG s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cC_mod61, cG_mod61] at hm
  norm_num at hm

theorem cD_ne_cE (t s : ℕ) : CGRowArithmetic.cD t ≠ CGRowArithmetic.cE s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cD_mod61, cE_mod61] at hm
  norm_num at hm

theorem cD_ne_cF (t s : ℕ) : CGRowArithmetic.cD t ≠ CGRowArithmetic.cF s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cD_mod61, cF_mod61] at hm
  norm_num at hm

theorem cD_ne_cG (t s : ℕ) : CGRowArithmetic.cD t ≠ CGRowArithmetic.cG s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cD_mod61, cG_mod61] at hm
  norm_num at hm

theorem cE_ne_cF (t s : ℕ) :
    CGRowArithmetic.cE t ≠ CGRowArithmetic.cF s := by
  intro h
  have hm := congrArg (· % 7745861623526935561764864) h
  rw [cE_mod_slope, cF_mod_slope] at hm
  norm_num at hm

theorem cE_ne_cG (t s : ℕ) : CGRowArithmetic.cE t ≠ CGRowArithmetic.cG s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cE_mod61, cG_mod61] at hm
  norm_num at hm

theorem cF_ne_cG (t s : ℕ) : CGRowArithmetic.cF t ≠ CGRowArithmetic.cG s := by
  intro h
  have hm := congrArg (· % 2 ^ 61) h
  rw [cF_mod61, cG_mod61] at hm
  norm_num at hm

theorem witnessOwnerUnique_cA_iff_clause (t : ℕ) :
    WitnessOwnerUnique (CGSixRowPriceIff.cA t) ↔
      ∀ h t', WitnessOwner h (CGSixRowPriceIff.cA t) → CGSixRowPriceIff.cA t = CGSixRowPriceIff.cA t' →
        h = ABWholeClassMergers.hA t' :=
  ⟨fun uniq => uniq.1, fun clause => ⟨clause, fun _h t' _ hc => absurd hc (cA_ne_cB t t'), fun _h t' _ hc => absurd hc (cA_ne_cC t t'), fun _h t' _ hc => absurd hc (cA_ne_cD t t'), fun _h t' _ hc => absurd hc (cA_ne_cE t t'), fun _h t' _ hc => absurd hc (cA_ne_cF t t'), fun _h t' _ hc => absurd hc (cA_ne_cG t t')⟩⟩

theorem witnessOwnerUnique_cB_iff_clause (t : ℕ) :
    WitnessOwnerUnique (CGSixRowPriceIff.cB t) ↔
      ∀ h t', WitnessOwner h (CGSixRowPriceIff.cB t) → CGSixRowPriceIff.cB t = CGSixRowPriceIff.cB t' →
        h = ABWholeClassMergers.hB t' :=
  ⟨fun uniq => uniq.2.1, fun clause => ⟨fun _h t' _ hc => absurd hc.symm (cA_ne_cB t' t), clause, fun _h t' _ hc => absurd hc (cB_ne_cC t t'), fun _h t' _ hc => absurd hc (cB_ne_cD t t'), fun _h t' _ hc => absurd hc (cB_ne_cE t t'), fun _h t' _ hc => absurd hc (cB_ne_cF t t'), fun _h t' _ hc => absurd hc (cB_ne_cG t t')⟩⟩

theorem witnessOwnerUnique_cC_iff_clause (t : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cC t) ↔
      ∀ h t', WitnessOwner h (CGRowArithmetic.cC t) → CGRowArithmetic.cC t = CGRowArithmetic.cC t' →
        h = CGWholeClassMergers.hC t' :=
  ⟨fun uniq => uniq.2.2.1, fun clause => ⟨fun _h t' _ hc => absurd hc.symm (cA_ne_cC t' t), fun _h t' _ hc => absurd hc.symm (cB_ne_cC t' t), clause, fun _h t' _ hc => absurd hc (cC_ne_cD t t'), fun _h t' _ hc => absurd hc (cC_ne_cE t t'), fun _h t' _ hc => absurd hc (cC_ne_cF t t'), fun _h t' _ hc => absurd hc (cC_ne_cG t t')⟩⟩

theorem witnessOwnerUnique_cD_iff_clause (t : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cD t) ↔
      ∀ h t', WitnessOwner h (CGRowArithmetic.cD t) → CGRowArithmetic.cD t = CGRowArithmetic.cD t' →
        h = CGWholeClassMergers.hD t' :=
  ⟨fun uniq => uniq.2.2.2.1, fun clause => ⟨fun _h t' _ hc => absurd hc.symm (cA_ne_cD t' t), fun _h t' _ hc => absurd hc.symm (cB_ne_cD t' t), fun _h t' _ hc => absurd hc.symm (cC_ne_cD t' t), clause, fun _h t' _ hc => absurd hc (cD_ne_cE t t'), fun _h t' _ hc => absurd hc (cD_ne_cF t t'), fun _h t' _ hc => absurd hc (cD_ne_cG t t')⟩⟩

theorem witnessOwnerUnique_cE_iff_clause (t : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cE t) ↔
      ∀ h t', WitnessOwner h (CGRowArithmetic.cE t) → CGRowArithmetic.cE t = CGRowArithmetic.cE t' →
        h = CGWholeClassMergers.hE t' :=
  ⟨fun uniq => uniq.2.2.2.2.1, fun clause => ⟨fun _h t' _ hc => absurd hc.symm (cA_ne_cE t' t), fun _h t' _ hc => absurd hc.symm (cB_ne_cE t' t), fun _h t' _ hc => absurd hc.symm (cC_ne_cE t' t), fun _h t' _ hc => absurd hc.symm (cD_ne_cE t' t), clause, fun _h t' _ hc => absurd hc (cE_ne_cF t t'), fun _h t' _ hc => absurd hc (cE_ne_cG t t')⟩⟩

theorem witnessOwnerUnique_cF_iff_clause (t : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cF t) ↔
      ∀ h t', WitnessOwner h (CGRowArithmetic.cF t) → CGRowArithmetic.cF t = CGRowArithmetic.cF t' →
        h = CGWholeClassMergers.hF t' :=
  ⟨fun uniq => uniq.2.2.2.2.2.1, fun clause => ⟨fun _h t' _ hc => absurd hc.symm (cA_ne_cF t' t), fun _h t' _ hc => absurd hc.symm (cB_ne_cF t' t), fun _h t' _ hc => absurd hc.symm (cC_ne_cF t' t), fun _h t' _ hc => absurd hc.symm (cD_ne_cF t' t), fun _h t' _ hc => absurd hc.symm (cE_ne_cF t' t), clause, fun _h t' _ hc => absurd hc (cF_ne_cG t t')⟩⟩

theorem witnessOwnerUnique_cG_iff_clause (t : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cG t) ↔
      ∀ h t', WitnessOwner h (CGRowArithmetic.cG t) → CGRowArithmetic.cG t = CGRowArithmetic.cG t' →
        h = CGWholeClassMergers.hG t' :=
  ⟨fun uniq => uniq.2.2.2.2.2.2, fun clause => ⟨fun _h t' _ hc => absurd hc.symm (cA_ne_cG t' t), fun _h t' _ hc => absurd hc.symm (cB_ne_cG t' t), fun _h t' _ hc => absurd hc.symm (cC_ne_cG t' t), fun _h t' _ hc => absurd hc.symm (cD_ne_cG t' t), fun _h t' _ hc => absurd hc.symm (cE_ne_cG t' t), fun _h t' _ hc => absurd hc.symm (cF_ne_cG t' t), clause⟩⟩

theorem witnessOwnerUnique_cA_iff_no_witness (t : ℕ) :
    WitnessOwnerUnique (CGSixRowPriceIff.cA t) ↔
      ∀ h, ¬ WitnessOwner h (CGSixRowPriceIff.cA t) :=
  (witnessOwnerUnique_cA_iff_clause t).trans
    (CGWitnessOwnerRows.unique_clause_A_iff_no_witness t)

theorem witnessOwnerUnique_cB_iff_no_witness (t : ℕ) :
    WitnessOwnerUnique (CGSixRowPriceIff.cB t) ↔
      ∀ h, ¬ WitnessOwner h (CGSixRowPriceIff.cB t) :=
  (witnessOwnerUnique_cB_iff_clause t).trans
    (CGWitnessOwnerRows.unique_clause_B_iff_no_witness t)

theorem unique_clause_C_iff (t : ℕ) :
    (∀ h t', WitnessOwner h (CGRowArithmetic.cC t) → CGRowArithmetic.cC t = CGRowArithmetic.cC t' →
        h = CGWholeClassMergers.hC t') ↔
      (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hC t) →
        ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cC t)) ∧
      ∀ h₁ h₂, WitnessOwner h₁ (CGRowArithmetic.cC t) →
        WitnessOwner h₂ (CGRowArithmetic.cC t) → h₁ = h₂ := by
  constructor
  · intro clause
    refine ⟨fun paid h hw => ?_, fun h₁ h₂ hw₁ hw₂ => ?_⟩
    · have heq := clause h t hw rfl
      rw [heq] at hw
      exact (CGWitnessOwnerRows.witnessOwner_C_iff_not_paid t).1 hw paid
    · rw [clause h₁ t hw₁ rfl, clause h₂ t hw₂ rfl]
  · rintro ⟨paid_none, sub⟩ h t' hw hc
    have ht : t = t' := cC_inj hc
    subst ht
    by_cases paid : Row314CommonRank.Paid
        CGWitnessSufficiency.stock (CGWholeClassMergers.hC t)
    · exact absurd hw (paid_none paid h)
    · exact sub h (CGWholeClassMergers.hC t) hw
        ((CGWitnessOwnerRows.witnessOwner_C_iff_not_paid t).2 paid)

theorem witnessOwnerUnique_cC_iff (t : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cC t) ↔
      (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hC t) →
        ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cC t)) ∧
      ∀ h₁ h₂, WitnessOwner h₁ (CGRowArithmetic.cC t) →
        WitnessOwner h₂ (CGRowArithmetic.cC t) → h₁ = h₂ :=
  (witnessOwnerUnique_cC_iff_clause t).trans (unique_clause_C_iff t)

theorem unique_clause_D_iff (t : ℕ) :
    (∀ h t', WitnessOwner h (CGRowArithmetic.cD t) → CGRowArithmetic.cD t = CGRowArithmetic.cD t' →
        h = CGWholeClassMergers.hD t') ↔
      (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hD t) →
        ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cD t)) ∧
      ∀ h₁ h₂, WitnessOwner h₁ (CGRowArithmetic.cD t) →
        WitnessOwner h₂ (CGRowArithmetic.cD t) → h₁ = h₂ := by
  constructor
  · intro clause
    refine ⟨fun paid h hw => ?_, fun h₁ h₂ hw₁ hw₂ => ?_⟩
    · have heq := clause h t hw rfl
      rw [heq] at hw
      exact (CGWitnessOwnerRows.witnessOwner_D_iff_not_paid t).1 hw paid
    · rw [clause h₁ t hw₁ rfl, clause h₂ t hw₂ rfl]
  · rintro ⟨paid_none, sub⟩ h t' hw hc
    have ht : t = t' := cD_inj hc
    subst ht
    by_cases paid : Row314CommonRank.Paid
        CGWitnessSufficiency.stock (CGWholeClassMergers.hD t)
    · exact absurd hw (paid_none paid h)
    · exact sub h (CGWholeClassMergers.hD t) hw
        ((CGWitnessOwnerRows.witnessOwner_D_iff_not_paid t).2 paid)

theorem witnessOwnerUnique_cD_iff (t : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cD t) ↔
      (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hD t) →
        ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cD t)) ∧
      ∀ h₁ h₂, WitnessOwner h₁ (CGRowArithmetic.cD t) →
        WitnessOwner h₂ (CGRowArithmetic.cD t) → h₁ = h₂ :=
  (witnessOwnerUnique_cD_iff_clause t).trans (unique_clause_D_iff t)

theorem unique_clause_E_iff (t : ℕ) :
    (∀ h t', WitnessOwner h (CGRowArithmetic.cE t) → CGRowArithmetic.cE t = CGRowArithmetic.cE t' →
        h = CGWholeClassMergers.hE t') ↔
      (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hE t) →
        ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cE t)) ∧
      ∀ h₁ h₂, WitnessOwner h₁ (CGRowArithmetic.cE t) →
        WitnessOwner h₂ (CGRowArithmetic.cE t) → h₁ = h₂ := by
  constructor
  · intro clause
    refine ⟨fun paid h hw => ?_, fun h₁ h₂ hw₁ hw₂ => ?_⟩
    · have heq := clause h t hw rfl
      rw [heq] at hw
      exact (CGWitnessOwnerRows.witnessOwner_E_iff_not_paid t).1 hw paid
    · rw [clause h₁ t hw₁ rfl, clause h₂ t hw₂ rfl]
  · rintro ⟨paid_none, sub⟩ h t' hw hc
    have ht : t = t' := cE_inj hc
    subst ht
    by_cases paid : Row314CommonRank.Paid
        CGWitnessSufficiency.stock (CGWholeClassMergers.hE t)
    · exact absurd hw (paid_none paid h)
    · exact sub h (CGWholeClassMergers.hE t) hw
        ((CGWitnessOwnerRows.witnessOwner_E_iff_not_paid t).2 paid)

theorem witnessOwnerUnique_cE_iff (t : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cE t) ↔
      (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hE t) →
        ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cE t)) ∧
      ∀ h₁ h₂, WitnessOwner h₁ (CGRowArithmetic.cE t) →
        WitnessOwner h₂ (CGRowArithmetic.cE t) → h₁ = h₂ :=
  (witnessOwnerUnique_cE_iff_clause t).trans (unique_clause_E_iff t)

theorem unique_clause_F_iff (t : ℕ) :
    (∀ h t', WitnessOwner h (CGRowArithmetic.cF t) → CGRowArithmetic.cF t = CGRowArithmetic.cF t' →
        h = CGWholeClassMergers.hF t') ↔
      (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hF t) →
        ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cF t)) ∧
      ∀ h₁ h₂, WitnessOwner h₁ (CGRowArithmetic.cF t) →
        WitnessOwner h₂ (CGRowArithmetic.cF t) → h₁ = h₂ := by
  constructor
  · intro clause
    refine ⟨fun paid h hw => ?_, fun h₁ h₂ hw₁ hw₂ => ?_⟩
    · have heq := clause h t hw rfl
      rw [heq] at hw
      exact (CGWitnessOwnerRows.witnessOwner_F_iff_not_paid t).1 hw paid
    · rw [clause h₁ t hw₁ rfl, clause h₂ t hw₂ rfl]
  · rintro ⟨paid_none, sub⟩ h t' hw hc
    have ht : t = t' := cF_inj hc
    subst ht
    by_cases paid : Row314CommonRank.Paid
        CGWitnessSufficiency.stock (CGWholeClassMergers.hF t)
    · exact absurd hw (paid_none paid h)
    · exact sub h (CGWholeClassMergers.hF t) hw
        ((CGWitnessOwnerRows.witnessOwner_F_iff_not_paid t).2 paid)

theorem witnessOwnerUnique_cF_iff (t : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cF t) ↔
      (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hF t) →
        ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cF t)) ∧
      ∀ h₁ h₂, WitnessOwner h₁ (CGRowArithmetic.cF t) →
        WitnessOwner h₂ (CGRowArithmetic.cF t) → h₁ = h₂ :=
  (witnessOwnerUnique_cF_iff_clause t).trans (unique_clause_F_iff t)

theorem unique_clause_G_iff (t : ℕ) :
    (∀ h t', WitnessOwner h (CGRowArithmetic.cG t) → CGRowArithmetic.cG t = CGRowArithmetic.cG t' →
        h = CGWholeClassMergers.hG t') ↔
      (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hG t) →
        ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cG t)) ∧
      ∀ h₁ h₂, WitnessOwner h₁ (CGRowArithmetic.cG t) →
        WitnessOwner h₂ (CGRowArithmetic.cG t) → h₁ = h₂ := by
  constructor
  · intro clause
    refine ⟨fun paid h hw => ?_, fun h₁ h₂ hw₁ hw₂ => ?_⟩
    · have heq := clause h t hw rfl
      rw [heq] at hw
      exact (CGWitnessOwnerRows.witnessOwner_G_iff_not_paid t).1 hw paid
    · rw [clause h₁ t hw₁ rfl, clause h₂ t hw₂ rfl]
  · rintro ⟨paid_none, sub⟩ h t' hw hc
    have ht : t = t' := cG_inj hc
    subst ht
    by_cases paid : Row314CommonRank.Paid
        CGWitnessSufficiency.stock (CGWholeClassMergers.hG t)
    · exact absurd hw (paid_none paid h)
    · exact sub h (CGWholeClassMergers.hG t) hw
        ((CGWitnessOwnerRows.witnessOwner_G_iff_not_paid t).2 paid)

theorem witnessOwnerUnique_cG_iff (t : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cG t) ↔
      (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hG t) →
        ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cG t)) ∧
      ∀ h₁ h₂, WitnessOwner h₁ (CGRowArithmetic.cG t) →
        WitnessOwner h₂ (CGRowArithmetic.cG t) → h₁ = h₂ :=
  (witnessOwnerUnique_cG_iff_clause t).trans (unique_clause_G_iff t)

#print axioms cA_mod61
#print axioms cE_ne_cF
#print axioms cG_inj
#print axioms witnessOwnerUnique_cA_iff_no_witness
#print axioms witnessOwnerUnique_cC_iff
#print axioms witnessOwnerUnique_cG_iff

end CollatzConjecture.CGWitnessUniqueRows

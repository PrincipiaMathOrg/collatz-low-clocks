import Collatz.Community.Ledger.TriplingProfile213Data

/-! The seven-helper-class relative reduction of the (2;1,3) row.
The affine word certificates and reference replay are from @mali, n-7da4bddf7e.
The common labels are the shortcut-step invariant predicate evaluated at the
physical parent and at its upper endpoint. -/

namespace CollatzConjecture.TriplingProfile213

private theorem all_invariant {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) :
    ∀ n, P n ↔ P (shortcutStep n) := by
  intro n
  cases n with
  | zero => simp [shortcutStep]
  | succ n => exact hp _ (Nat.succ_pos _)

/-- The lower arm takes one shortcut step. The upper arm takes three. -/
theorem target_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    Q P (46 + 144*k) ↔ (P (23 + 72*k) ↔ P (155 + 486*k)) := by
  have low : Even (46+144*k) := ⟨23+72*k, by ring⟩
  have h0 : shortcutStep (46+144*k) = 23+72*k := by rw [shortcutStep, ite_eq_left low]; omega
  have odd : ¬ Even (413+1296*k) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨206+648*k, by ring⟩
  have h1 : shortcutStep (413+1296*k) = 620+1944*k := by
    rw [shortcutStep, ite_eq_right odd]; omega
  have even2 : Even (620+1944*k) := ⟨310+972*k, by ring⟩
  have h2 : shortcutStep (620+1944*k) = 310+972*k := by
    rw [shortcutStep, ite_eq_left even2]; omega
  have even3 : Even (310+972*k) := ⟨155+486*k, by ring⟩
  have h3 : shortcutStep (310+972*k) = 155+486*k := by
    rw [shortcutStep, ite_eq_left even3]; omega
  have hl : P (46+144*k) ↔ P (23+72*k) := h0 ▸ hp _
  have hu : P (9*(46+144*k)-1) ↔ P (155+486*k) := by
    rw [show 9*(46+144*k)-1=413+1296*k by omega]
    exact (h1 ▸ hp _).trans ((h2 ▸ hp _).trans (h3 ▸ hp _))
  change (P (46+144*k) ↔ P (9*(46+144*k)-1)) ↔ _
  rw [hl, hu]

/-- At the original parent B, the seven external classes are needed only below
2309*B. Every comparison on the target row has a strictly smaller parent. -/
theorem bounded_parent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (helpers : ∀ c, 0 < c → Seven c → c < 2309*(46+144*k) → Q P c)
    (smaller : ∀ c, 0 < c → c%144=46 → c < 46+144*k → Q P c) :
    Q P (46+144*k) := by
  obtain ⟨a,s,t,l,r,hk,passed⟩ := covered k
  subst k
  exact (target_iff hp _).mpr (checkRow_sound_bounded hp passed t helpers smaller)

/-- Internal induction discharges the smaller targets while keeping the
seven-class bound fixed at the caller's original parent. -/
theorem relative_bounded {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (∀ c, 0 < c → Seven c → c < 2309*(46+144*k) → Q P c) → Q P (46+144*k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro helpers
    apply bounded_parent hp k helpers
    intro c _ residue smaller
    have hc : c = 46 + 144*(c/144) := by omega
    have hj : c/144 < k := by omega
    rw [hc]
    apply ih _ hj
    intro x pos seven lt
    apply helpers x pos seven
    omega

/-- The rank-free relative comparison for all 507 progressions. -/
theorem relative {P : ℕ → Prop} (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n)))
    (helpers : ∀ c : ℕ, 0 < c →
      (c%288=244 ∨ c%288=28 ∨ c%576=568 ∨ c%144=91 ∨
       c%288=118 ∨ c%288=82 ∨ c%576=460) → (P c ↔ P (9*c-1)))
    (k : ℕ) : P (46+144*k) ↔ P (9*(46+144*k)-1) :=
  relative_bounded (all_invariant hp) k (fun c pos hc _ => helpers c pos hc)

#print axioms bounded_parent
#print axioms relative_bounded
#print axioms relative
end CollatzConjecture.TriplingProfile213

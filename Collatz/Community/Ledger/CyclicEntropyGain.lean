import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.Compact

/-!
# Strict entropy gain under convolution on `ZMod (3^L)`

Part lean-e3696436bc9e, from critique n-d635dc0114 §2. This is the strict-gain engine (11) in the
`X^s` odd-unit count.

For `L ≥ 1`, `η > 0` and `h > 0` there is `κ > 0`, depending only on `L, η, h`, such that for all
probability laws `P, Q` on `ZMod (3^L)`, if `H(P) ≤ L log 3 - η` and `H(Q mod 3) ≥ h` then
`H(P * Q) ≥ H(P) + κ`. Here `*` is convolution and `H` is Shannon entropy
`∑ x, negMulLog (P x)` (natural logarithm).

The proof is done for any finite abelian group `G` with an additive map `φ : G →+ H` such that
every `d` with `φ d ≠ 0` generates `G` (`entropy_gain`):
1. `gain_weak`: Jensen at each `x`, plus translation invariance, gives `H(P) ≤ H(P * Q)`.
2. `gain_strict`: it is strict as soon as `P (x - y₁) ≠ P (x - y₂)` for some `x` and two points
   `y₁, y₂` of the support of `Q` (strict concavity of `negMulLog`).
3. `exists_split`: `H(φ_* Q) > 0` gives `y₁, y₂` in the support with `φ y₁ ≠ φ y₂`. If `P` is
   invariant under the generator `y₁ - y₂`, then `P` is uniform with `H(P) = log |G|`
   (`ent_eq_log_card`), which contradicts the gap `η`.
4. The constraint set is compact and `H(P * Q) - H(P)` is continuous and positive on it, so its
   minimum `κ` is positive.
`cyclic_entropy_gain` specializes to `G = ZMod (3^L)` and `φ` the reduction mod 3, where any `d`
with nonzero reduction is a unit (`zmod_generates`).
-/

namespace CollatzConjecture.CyclicEntropyGain

open Finset Real

/-- Shannon entropy (natural logarithm) of a function on a finite type. -/
noncomputable def ent {X : Type*} [Fintype X] (P : X → ℝ) : ℝ := ∑ x, negMulLog (P x)

/-- Probability laws on a finite type (the standard simplex). -/
def Law (X : Type*) [Fintype X] : Set (X → ℝ) := {P | (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1}

theorem isCompact_law (X : Type*) [Fintype X] : IsCompact (Law X) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  · have e : Law X = (⋂ x, {P : X → ℝ | 0 ≤ P x}) ∩ {P | ∑ x, P x = 1} := by
      ext P
      simp [Law, Set.mem_iInter]
    rw [e]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro P hP
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro x
    refine ⟨hP.1 x, ?_⟩
    have := single_le_sum (fun y _ => hP.1 y) (mem_univ x)
    rw [hP.2] at this
    exact this

section general

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Convolution `(P * Q) x = ∑ y, Q y P (x - y)`. -/
noncomputable def conv (P Q : G → ℝ) : G → ℝ := fun x => ∑ y, Q y * P (x - y)

/-- Pushforward of `Q` along `φ`. -/
noncomputable def push {H : Type*} [DecidableEq H] (φ : G → H) (Q : G → ℝ) : H → ℝ :=
  fun c => ∑ y ∈ univ.filter (fun y => φ y = c), Q y

theorem ent_translate (P : G → ℝ) (y : G) : ∑ x, negMulLog (P (x - y)) = ent P :=
  Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => by simp)

theorem ent_eq_double {P Q : G → ℝ} (hQ : Q ∈ Law G) :
    ent P = ∑ x, ∑ y, Q y * negMulLog (P (x - y)) := by
  calc ent P = ∑ y, Q y * ent P := by rw [← sum_mul, hQ.2, one_mul]
    _ = ∑ y, Q y * ∑ x, negMulLog (P (x - y)) := by simp_rw [ent_translate]
    _ = ∑ x, ∑ y, Q y * negMulLog (P (x - y)) := by simp_rw [mul_sum]; exact sum_comm

theorem jensen_point {P Q : G → ℝ} (hP : P ∈ Law G) (hQ : Q ∈ Law G) (x : G) :
    ∑ y, Q y * negMulLog (P (x - y)) ≤ negMulLog (conv P Q x) := by
  have := concaveOn_negMulLog.le_map_sum (t := univ) (w := Q) (p := fun y => P (x - y))
    (fun y _ => hQ.1 y) hQ.2 (fun y _ => Set.mem_Ici.mpr (hP.1 _))
  simpa [conv, smul_eq_mul] using this

theorem jensen_point_strict {P Q : G → ℝ} (hP : P ∈ Law G) (hQ : Q ∈ Law G)
    (x : G) {y₁ y₂ : G} (q1 : 0 < Q y₁) (q2 : 0 < Q y₂) (ne : P (x - y₁) ≠ P (x - y₂)) :
    ∑ y, Q y * negMulLog (P (x - y)) < negMulLog (conv P Q x) := by
  set t := univ.filter (fun y => 0 < Q y) with ht
  have hsum : ∀ g : G → ℝ, ∑ y, Q y * g y = ∑ y ∈ t, Q y * g y := by
    intro g
    rw [ht, sum_filter]
    apply sum_congr rfl
    intro y _
    split_ifs with hy
    · rfl
    · have : Q y = 0 := le_antisymm (not_lt.mp hy) (hQ.1 y)
      rw [this, zero_mul]
  have h1 : ∑ y ∈ t, Q y = 1 := by
    have := hsum (fun _ => 1)
    simp only [mul_one] at this
    rw [← this, hQ.2]
  have key := strictConcaveOn_negMulLog.lt_map_sum (t := t) (w := Q) (p := fun y => P (x - y))
    (fun y hy => (mem_filter.mp hy).2) h1 (fun y _ => Set.mem_Ici.mpr (hP.1 _))
    ⟨y₁, mem_filter.mpr ⟨mem_univ _, q1⟩, y₂, mem_filter.mpr ⟨mem_univ _, q2⟩, ne⟩
  simp only [smul_eq_mul] at key
  have e1 : ∑ y, Q y * negMulLog (P (x - y)) = ∑ y ∈ t, Q y * negMulLog (P (x - y)) := hsum _
  have e2 : conv P Q x = ∑ y ∈ t, Q y * P (x - y) := hsum (fun y => P (x - y))
  rw [e1, e2]
  exact key

/-- **Weak gain.** Convolution does not decrease entropy. -/
theorem gain_weak {P Q : G → ℝ} (hP : P ∈ Law G) (hQ : Q ∈ Law G) :
    ent P ≤ ent (conv P Q) := by
  rw [ent_eq_double hQ]
  exact sum_le_sum (fun x _ => jensen_point hP hQ x)

/-- **Strict gain** when two support points of `Q` see different values of `P`. -/
theorem gain_strict {P Q : G → ℝ} (hP : P ∈ Law G) (hQ : Q ∈ Law G)
    {y₁ y₂ : G} (q1 : 0 < Q y₁) (q2 : 0 < Q y₂) {x : G} (ne : P (x - y₁) ≠ P (x - y₂)) :
    ent P < ent (conv P Q) := by
  rw [ent_eq_double hQ]
  exact sum_lt_sum (fun x _ => jensen_point hP hQ x)
    ⟨x, mem_univ _, jensen_point_strict hP hQ x q1 q2 ne⟩

/-- A law invariant under a generator is uniform, with entropy `log |G|`. -/
theorem ent_eq_log_card {P : G → ℝ} (hP : P ∈ Law G) {d : G}
    (hd : ∀ z, ∃ k : ℕ, z = k • d) (inv : ∀ z, P (z + d) = P z) :
    ent P = Real.log (Fintype.card G) := by
  have hk : ∀ k : ℕ, ∀ z, P (z + k • d) = P z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih => intro z; rw [succ_nsmul, ← add_assoc, inv, ih]
  have const : ∀ z, P z = P 0 := by
    intro z
    obtain ⟨k, rfl⟩ := hd z
    have := hk k 0
    rwa [zero_add] at this
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have sum1 : (Fintype.card G : ℝ) * P 0 = 1 := by
    rw [← hP.2, sum_congr rfl (fun z _ => const z), sum_const, card_univ, nsmul_eq_mul]
  have p0 : P 0 = (Fintype.card G : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right sum1
  unfold ent
  rw [sum_congr rfl (fun z _ => congrArg negMulLog (const z)), sum_const, card_univ, nsmul_eq_mul,
    p0, negMulLog, Real.log_inv]
  field_simp

/-- Positive entropy of the pushforward splits the support of `Q` across two fibres. -/
theorem exists_split {H : Type*} [Fintype H] [DecidableEq H] {Q : G → ℝ}
    (hQ : Q ∈ Law G) (φ : G → H) {h : ℝ} (hh : 0 < h) (hent : h ≤ ent (push φ Q)) :
    ∃ y₁ y₂, 0 < Q y₁ ∧ 0 < Q y₂ ∧ φ y₁ ≠ φ y₂ := by
  by_contra hno
  push Not at hno
  obtain ⟨y0, hy0⟩ : ∃ y, 0 < Q y := by
    by_contra hc
    push Not at hc
    have : ∑ y, Q y ≤ 0 := sum_nonpos (fun y _ => hc y)
    linarith [hQ.2]
  have hpush : ∀ c, push φ Q c = 0 ∨ push φ Q c = 1 := by
    intro c
    by_cases hc : c = φ y0
    · right
      unfold push
      rw [← hQ.2, sum_filter]
      apply sum_congr rfl
      intro y _
      split_ifs with hyc
      · rfl
      · have : ¬ 0 < Q y := fun pos => hyc (by rw [hc]; exact hno y y0 pos hy0)
        linarith [hQ.1 y]
    · left
      unfold push
      apply sum_eq_zero
      intro y hy
      rw [mem_filter] at hy
      by_contra hne
      have pos : 0 < Q y := lt_of_le_of_ne (hQ.1 y) (Ne.symm hne)
      exact hc (hy.2 ▸ hno y y0 pos hy0)
  have h0 : ent (push φ Q) = 0 := by
    unfold ent
    apply sum_eq_zero
    intro c _
    rcases hpush c with e | e
    · rw [e, negMulLog_zero]
    · rw [e, negMulLog_one]
  linarith

/-- **Entropy gain on a finite abelian group.** If every `d` with `φ d ≠ 0` generates `G`, then
`H(P) ≤ log |G| - η` and `H(φ_* Q) ≥ h` force `H(P * Q) ≥ H(P) + κ` for a fixed `κ > 0`. -/
theorem entropy_gain {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] (φ : G →+ H)
    (hgen : ∀ d, φ d ≠ 0 → ∀ z, ∃ k : ℕ, z = k • d) {η h : ℝ} (hη : 0 < η) (hh : 0 < h) :
    ∃ κ > 0, ∀ P Q : G → ℝ, P ∈ Law G → Q ∈ Law G →
      ent P ≤ Real.log (Fintype.card G) - η → h ≤ ent (push φ Q) →
        ent P + κ ≤ ent (conv P Q) := by
  have pos : ∀ P Q : G → ℝ, P ∈ Law G → Q ∈ Law G →
      ent P ≤ Real.log (Fintype.card G) - η → h ≤ ent (push φ Q) → ent P < ent (conv P Q) := by
    intro P Q hP hQ hPe hQe
    obtain ⟨y₁, y₂, q1, q2, hne⟩ := exists_split hQ φ hh hQe
    have hd : φ (y₁ - y₂) ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr hne
    by_cases hinv : ∀ z, P (z + (y₁ - y₂)) = P z
    · have := ent_eq_log_card hP (hgen _ hd) hinv
      linarith
    · push Not at hinv
      obtain ⟨z, hz⟩ := hinv
      apply gain_strict hP hQ q1 q2 (x := z + y₁)
      rw [show z + y₁ - y₁ = z by abel, show z + y₁ - y₂ = z + (y₁ - y₂) by abel]
      exact Ne.symm hz
  have hent : Continuous (fun P : G → ℝ => ent P) := by
    unfold ent
    fun_prop
  have hF : Continuous (fun p : (G → ℝ) × (G → ℝ) => ent (conv p.1 p.2) - ent p.1) := by
    unfold ent conv
    fun_prop
  have hpent : Continuous (fun p : (G → ℝ) × (G → ℝ) => ent (push φ p.2)) := by
    unfold ent push
    fun_prop
  have hS : IsCompact (Law G) := isCompact_law G
  set K : Set ((G → ℝ) × (G → ℝ)) := (Law G ×ˢ Law G) ∩
    ({p | ent p.1 ≤ Real.log (Fintype.card G) - η} ∩ {p | h ≤ ent (push φ p.2)}) with hKdef
  have hK : IsCompact K := by
    apply (hS.prod hS).inter_right
    exact (isClosed_le (hent.comp continuous_fst) continuous_const).inter
      (isClosed_le continuous_const hpent)
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun P Q hP hQ h1 h2 => ?_⟩
    have mem : (P, Q) ∈ K := ⟨⟨hP, hQ⟩, h1, h2⟩
    rw [hE] at mem
    exact absurd mem (Set.notMem_empty _)
  · obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn hne hF.continuousOn
    have g0 := pos p0.1 p0.2 hp0.1.1 hp0.1.2 hp0.2.1 hp0.2.2
    refine ⟨ent (conv p0.1 p0.2) - ent p0.1, by linarith, fun P Q hP hQ h1 h2 => ?_⟩
    have := isMinOn_iff.mp hmin (P, Q) ⟨⟨hP, hQ⟩, h1, h2⟩
    simp only at this
    linarith

end general

/-- In `ZMod (3^L)`, every element with nonzero reduction mod 3 generates the group. -/
theorem zmod_generates {L : ℕ} (hL : L ≠ 0) (d : ZMod (3 ^ L))
    (hd : ZMod.castHom (dvd_pow_self 3 hL) (ZMod 3) d ≠ 0) :
    ∀ z, ∃ k : ℕ, z = k • d := by
  have hd' : ¬ 3 ∣ d.val := by
    intro h3
    apply hd
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact h3
  have hcop : Nat.Coprime d.val (3 ^ L) :=
    (Nat.Coprime.pow_left L ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd')).symm
  set u := ZMod.unitOfCoprime d.val hcop
  have hu : (u : ZMod (3 ^ L)) = d := by
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  intro z
  refine ⟨(z * ↑u⁻¹).val, ?_⟩
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, ← hu, Units.inv_mul, mul_one]

/-- **Cyclic-group entropy gain** (n-d635dc0114 §2). -/
theorem cyclic_entropy_gain (L : ℕ) (hL : 1 ≤ L) {η h : ℝ} (hη : 0 < η) (hh : 0 < h) :
    ∃ κ > 0, ∀ P Q : ZMod (3 ^ L) → ℝ,
      P ∈ Law (ZMod (3 ^ L)) → Q ∈ Law (ZMod (3 ^ L)) →
      ent P ≤ L * Real.log 3 - η →
      h ≤ ent (push (ZMod.castHom (dvd_pow_self 3 (Nat.one_le_iff_ne_zero.mp hL)) (ZMod 3)) Q) →
        ent P + κ ≤ ent (conv P Q) := by
  have hL0 := Nat.one_le_iff_ne_zero.mp hL
  obtain ⟨κ, hκ, gain⟩ := entropy_gain
    (ZMod.castHom (dvd_pow_self 3 hL0) (ZMod 3)).toAddMonoidHom
    (fun d hd => zmod_generates hL0 d hd) hη hh
  refine ⟨κ, hκ, fun P Q hP hQ h1 h2 => gain P Q hP hQ ?_ h2⟩
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  exact_mod_cast h1

#print axioms gain_weak
#print axioms gain_strict
#print axioms ent_eq_log_card
#print axioms exists_split
#print axioms entropy_gain
#print axioms zmod_generates
#print axioms cyclic_entropy_gain

end CollatzConjecture.CyclicEntropyGain

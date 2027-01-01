import Mathlib

/-!
Finite ternary parent sieve. For finitely many parent addresses `β q + δ q * t` with positive
stride, each carrying a predicate `Pays q` that holds on a ternary child of every normalized
ternary parameter class, any ternary ball `a + 3^k * s` has one normalized ternary child on
which every actual occurrence `β q + δ q * t = a + 3^k * s` pays.
-/

namespace CollatzConjecture.OriginalSparseTernaryParentSieve

/-- One parent address. -/
private theorem single (β δ : ℕ) (P : ℕ → Prop) (hδ : 0 < δ)
    (loc : ∀ l t₀ : ℕ, t₀ < 3^l → ∃ r E : ℕ, ∀ u : ℕ, P (t₀ + 3^l*(r + 3^E*u)))
    (a k : ℕ) :
    ∃ r E : ℕ, r < 3^E ∧ ∀ u t : ℕ, β + δ*t = a + 3^k*(r + 3^E*u) → P t := by
  by_cases h : ∃ t s : ℕ, β + δ*t = a + 3^k*s
  swap
  · exact ⟨0, 0, by norm_num, fun u t ht => absurd ⟨t, _, ht⟩ h⟩
  obtain ⟨t₀, s₀, h0⟩ := h
  obtain ⟨r', E', hp⟩ := loc k (t₀ % 3^k) (Nat.mod_lt _ (by positivity))
  obtain ⟨e, δ', nd, hδe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hδ.ne' 3 (by norm_num)
  have le0 : t₀ / 3^k ≤ r' + 3^E' * t₀ :=
    le_trans (Nat.div_le_self _ _)
      (le_trans (Nat.le_mul_of_pos_left t₀ (by positivity)) (Nat.le_add_left _ _))
  obtain ⟨m0, hm0⟩ : ∃ m0, t₀ / 3^k + m0 = r' + 3^E' * t₀ := ⟨_, Nat.add_sub_of_le le0⟩
  have hs : β + δ*(t₀ + 3^k*m0) = a + 3^k*(s₀ + δ*m0) := by
    rw [mul_add, ← add_assoc, h0]; ring
  set s := s₀ + δ*m0 with hsdef
  set F := E' + e + s with hF
  refine ⟨s, F, ?_, ?_⟩
  · calc s < 3^s := Nat.lt_pow_self (by norm_num)
      _ ≤ 3^F := Nat.pow_le_pow_right (by norm_num) (by omega)
  intro u t ht
  have e1 : δ*t = δ*(t₀ + 3^k*m0) + 3^k*(3^F*u) := by
    have : β + δ*t = (β + δ*(t₀ + 3^k*m0)) + 3^k*(3^F*u) := by rw [ht, hs]; ring
    omega
  have tge : t₀ + 3^k*m0 ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ hδ
    omega
  obtain ⟨d, hd⟩ : ∃ d, t = t₀ + 3^k*m0 + d := ⟨_, (Nat.add_sub_of_le tge).symm⟩
  have e2 : δ*d = 3^e * (3^(k+E') * (3^s*u)) := by
    have : δ*t = δ*(t₀ + 3^k*m0) + δ*d := by rw [hd, mul_add]
    have : δ*d = 3^k*(3^F*u) := by omega
    rw [this, hF, pow_add, pow_add, pow_add]; ring
  have e3 : δ'*d = 3^(k+E') * (3^s*u) := by
    rw [hδe, mul_assoc] at e2
    exact Nat.eq_of_mul_eq_mul_left (by positivity) e2
  have cop : Nat.Coprime (3^(k+E')) δ' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr nd)
  have dv : 3^(k+E') ∣ d := by
    apply cop.dvd_of_dvd_mul_left
    rw [e3]; exact Dvd.intro _ rfl
  obtain ⟨m', hm'⟩ := dv
  have md := Nat.mod_add_div t₀ (3^k)
  have ex : 3^k*(r' + 3^E'*(t₀ + m')) = 3^k*(t₀/3^k) + 3^k*m0 + 3^(k+E')*m' := by
    calc 3^k*(r' + 3^E'*(t₀ + m')) = 3^k*(r' + 3^E'*t₀) + 3^k*3^E'*m' := by ring
      _ = 3^k*(t₀/3^k) + 3^k*m0 + 3^(k+E')*m' := by rw [← hm0, pow_add]; ring
  have := hp (t₀ + m')
  convert this using 1
  omega

private theorem sieve {ι : Type*} (β δ : ι → ℕ) (Pays : ι → ℕ → Prop) :
    ∀ qs : List ι, (∀ q ∈ qs, 0 < δ q) →
      (∀ q ∈ qs, ∀ l t₀ : ℕ, t₀ < 3^l → ∃ r E : ℕ, ∀ u : ℕ, Pays q (t₀+3^l*(r+3^E*u))) →
      ∀ a k : ℕ, ∃ r E : ℕ, r < 3^E ∧ ∀ u : ℕ, ∀ q ∈ qs, ∀ t : ℕ,
        β q + δ q*t = a + 3^k*(r+3^E*u) → Pays q t
  | [], _, _, _, _ => ⟨0, 0, by norm_num, fun _ q hq => by simp at hq⟩
  | q :: qs, pos, loc, a, k => by
    obtain ⟨r1, E1, h1, P1⟩ :=
      single (β q) (δ q) (Pays q) (pos q (by simp)) (loc q (by simp)) a k
    obtain ⟨r2, E2, h2, P2⟩ := sieve β δ Pays qs
      (fun q' h => pos q' (List.mem_cons_of_mem _ h))
      (fun q' h => loc q' (List.mem_cons_of_mem _ h)) (a + 3^k*r1) (k + E1)
    refine ⟨r1 + 3^E1*r2, E1 + E2, ?_, ?_⟩
    · have : 3^E1 * (r2 + 1) ≤ 3^E1 * 3^E2 := Nat.mul_le_mul_left _ h2
      rw [pow_add]; nlinarith
    intro u q' hq' t ht
    rcases List.mem_cons.mp hq' with rfl | hq'
    · apply P1 (r2 + 3^E2*u) t
      rw [ht, pow_add]; ring
    · apply P2 u q' hq' t
      rw [ht, pow_add, pow_add]; ring

/-- **Finite parent sieve.** -/
theorem finite_parent_sieve {ι : Type*} (qs : List ι) (β δ : ι → ℕ)
    (Pays : ι → ℕ → Prop) (positive : ∀ q ∈ qs, 0 < δ q)
    (localPays : ∀ q ∈ qs, ∀ l t₀ : ℕ, t₀ < 3^l →
      ∃ r E : ℕ, ∀ u : ℕ, Pays q (t₀+3^l*(r+3^E*u)))
    (a k : ℕ) :
    ∃ r E : ℕ, r < 3^E ∧ ∀ u : ℕ, ∀ q ∈ qs, ∀ t : ℕ,
      β q + δ q*t = a + 3^k*(r+3^E*u) → Pays q t :=
  sieve β δ Pays qs positive localPays a k


end CollatzConjecture.OriginalSparseTernaryParentSieve

import Collatz.Community.Ledger.TriplingClockThirteenFixedWidthDescent

/-!
# Clock 13, row (0,3): the fixed-width descent is met at every residual height

`TriplingClockThirteenFixedWidthDescent.row_zero … row_ten` prove the comparison
at B(j) = `residualParent13 j` whenever X(j) = `crestResidualX13 j` = 2^h m with
h = c + 11 q ≥ 54 (c = 2, …, 12) and 2187^q · 3^f · m lies in one residue class
modulo 2^k, k ≤ 12. Here the hypotheses are shown to be met at every height:
for every h ≥ 54 there are j₀ and k ≤ 12 such that for every t the index
j = j₀ + 2^(h − 54 + k) t has X(j) = 2^h m with m odd (exact height h) and the
comparison at B(j) follows from the original hypothesis below B(j), for every
compatible weight and every invariant label.

The proof solves two congruences modulo powers of two (`solve`): one for the
cofactor m, one for the index j (X(j) = 2^54 (2196667297 + 3^20 j)). All eleven
rows lie on the side 3^(h − 1) m ≡ 5 mod 8 of the crest guard (`hard_side`), the
side not reached by `triplingClockThirteenResidualOddCrestHalfReturn`.
At each height this is one class of j modulo 2^(h − 54 + k) out of the
2^(h − 54) · 2^(k − 1) classes of exact height h with a given k; the other odd
cofactors stay open.
-/
namespace CollatzConjecture.TriplingClockThirteenFixedWidthHeights
open TriplingClockThirteenDepthZeroPhaseThreeResidual TriplingClockThirteenResidualCrestReturn
open TriplingClockThirteenFixedWidthDescent

/-- An odd multiplier reaches every residue modulo every power of two. -/
theorem solve (a c r : ℕ) (ha : a % 2 = 1) : ∀ N : ℕ, ∃ j z : ℕ, c + a*j = r + 2^N*z := by
  intro N
  induction N with
  | zero =>
    have h1 : 1*r ≤ a*r := Nat.mul_le_mul_right r (by omega)
    refine ⟨r, c + a*r - r, ?_⟩
    rw [pow_zero, one_mul]
    omega
  | succ N ih =>
    obtain ⟨j, z, h⟩ := ih
    rcases Nat.even_or_odd' z with ⟨y, rfl | rfl⟩
    · exact ⟨j, y, by rw [h, pow_succ]; ring⟩
    · obtain ⟨y', hy'⟩ : ∃ y', 2*y+1+a = 2*y' := ⟨(2*y+1+a)/2, by omega⟩
      refine ⟨j + 2^N, y', ?_⟩
      calc c + a*(j + 2^N) = (c + a*j) + 2^N*a := by ring
        _ = r + 2^N*(2*y+1) + 2^N*a := by rw [h]
        _ = r + 2^N*(2*y+1+a) := by ring
        _ = r + 2^N*(2*y') := by rw [hy']
        _ = r + 2^(N+1)*y' := by rw [pow_succ]; ring

/-- At height h = c + 11 q ≥ 54 the residue condition on the cofactor is met on a full
class of indices j modulo 2^(h − 54 + k), and the cofactor is odd there. -/
theorem heights (c k F M rp q : ℕ) (hM : 2^k = M) (hk : 1 ≤ k) (hF : F % 2 = 1) (hr : rp < M)
    (hrp : rp % 2 = 1) (hh : 54 ≤ c+11*q) :
    ∃ j0 : ℕ, ∀ t : ℕ, ∃ m : ℕ, Odd m ∧
      crestResidualX13 (j0 + 2^(c+11*q-54+k)*t) = 2^(c+11*q)*m ∧ (2187^q*(F*m)) % M = rp := by
  obtain ⟨e, he⟩ : ∃ e, c+11*q = 54+e := ⟨c+11*q-54, by omega⟩
  have hX : ∀ j, crestResidualX13 j =
      39571640080904618663477248+62812323716259432401731584*j := fun j => by
    unfold crestResidualX13
    omega
  have hMe : Even M := by
    rw [← hM]
    exact Nat.even_pow.mpr ⟨even_two, by omega⟩
  have h2187 : Odd (2187:ℕ) := Nat.odd_iff.mpr (by norm_num)
  have hodd : (2187^q*F) % 2 = 1 := Nat.odd_iff.mp (h2187.pow.mul (Nat.odd_iff.mpr hF))
  obtain ⟨m0, z0, h0⟩ := solve (2187^q*F) 0 rp hodd k
  obtain ⟨j0, z, hj⟩ := solve 3486784401 2196667297 (2^e*m0) (by norm_num) (e+k)
  rw [hM] at h0
  rw [pow_add, hM] at hj
  have hm0 : Odd m0 := by
    have h1 : Odd (0 + 2187^q*F*m0) := by
      rw [h0]
      exact (Nat.odd_iff.mpr hrp).add_even (hMe.mul_right z0)
    rw [zero_add] at h1
    exact (Nat.odd_mul.mp h1).2
  refine ⟨j0, fun t => ⟨m0 + M*(z + 3486784401*t), hm0.add_even (hMe.mul_right _), ?_, ?_⟩⟩
  · rw [show c+11*q-54+k = e+k by omega, he, pow_add, pow_add, hM, hX]
    calc 39571640080904618663477248+62812323716259432401731584*(j0 + 2^e*M*t)
        = 18014398509481984*(2196667297 + 3486784401*j0)
          + 62812323716259432401731584*(2^e*M*t) := by ring
      _ = 18014398509481984*(2^e*m0 + 2^e*M*z)
          + 62812323716259432401731584*(2^e*M*t) := by rw [hj]
      _ = 2^54*2^e*(m0 + M*(z + 3486784401*t)) := by ring
  · have e1 : 2187^q*(F*(m0 + M*(z + 3486784401*t)))
        = rp + M*(z0 + 2187^q*F*(z + 3486784401*t)) := by
      calc 2187^q*(F*(m0 + M*(z + 3486784401*t)))
          = (0 + 2187^q*F*m0) + M*(2187^q*F*(z + 3486784401*t)) := by ring
        _ = rp + M*z0 + M*(2187^q*F*(z + 3486784401*t)) := by rw [h0]
        _ = rp + M*(z0 + 2187^q*F*(z + 3486784401*t)) := by ring
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- The rows sit on the hard side of the crest guard: 3^(h − 1) m ≡ 5 mod 8. -/
theorem hard_side (c1 F G3 M rp q m : ℕ) (hG : 3^c1 = G3*F) (h8 : 8 ∣ M)
    (hres : (G3*rp) % 8 = 5) (res : (2187^q*(F*m)) % M = rp) :
    (3^(c1+11*q)*m) % 8 = 5 := by
  have h81 : (81:ℕ)^q % 8 = 1 := by rw [Nat.pow_mod]; norm_num
  have hA : (2187^q*(F*m)) % 8 = rp % 8 := by
    have h := Nat.mod_mod_of_dvd (2187^q*(F*m)) h8
    rw [res] at h
    exact h.symm
  have h1 : (G3*81^q) % 8 = G3 % 8 := by rw [Nat.mul_mod, h81, mul_one, Nat.mod_mod]
  have key : 3^(c1+11*q)*m = G3*81^q*(2187^q*(F*m)) := by
    rw [pow_add, pow_mul, hG, show (3:ℕ)^11 = 2187*81 by norm_num, mul_pow]
    ring
  rw [key]
  calc (G3*81^q*(2187^q*(F*m))) % 8
      = ((G3*81^q) % 8 * ((2187^q*(F*m)) % 8)) % 8 := Nat.mul_mod _ _ _
    _ = (G3 % 8 * (rp % 8)) % 8 := by rw [h1, hA]
    _ = (G3*rp) % 8 := (Nat.mul_mod _ _ _).symm
    _ = 5 := hres

/-- A row of the fixed-width descent, transported to its class of indices. -/
theorem cover (c k F M rp q c1 G3 : ℕ) (hM : 2^k = M) (hk : 1 ≤ k) (hF : F % 2 = 1)
    (hr : rp < M) (hrp : rp % 2 = 1) (hc : c = c1+1) (hG : 3^c1 = G3*F) (h8 : 8 ∣ M)
    (hres : (G3*rp) % 8 = 5) (hh : 54 ≤ c+11*q)
    (row : ∀ (P : ℕ → Prop) (W : ℕ → ℕ), (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingRaisedWeightCompatible W → ∀ j m : ℕ, crestResidualX13 j = 2^(c+11*q)*m →
      (2187^q*(F*m)) % M = rp → TriplingAgreementBelowWith W P (residualParent13 j) →
      (P (residualParent13 j) ↔ P (9*residualParent13 j-1))) :
    ∃ j0 : ℕ, ∀ t : ℕ,
      (∃ m : ℕ, Odd m ∧ crestResidualX13 (j0 + 2^(c+11*q-54+k)*t) = 2^(c+11*q)*m ∧
        (3^(c+11*q-1)*m) % 8 = 5) ∧
      ∀ (P : ℕ → Prop) (W : ℕ → ℕ), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingRaisedWeightCompatible W →
        TriplingAgreementBelowWith W P (residualParent13 (j0 + 2^(c+11*q-54+k)*t)) →
        (P (residualParent13 (j0 + 2^(c+11*q-54+k)*t)) ↔
          P (9*residualParent13 (j0 + 2^(c+11*q-54+k)*t)-1)) := by
  obtain ⟨j0, hj⟩ := heights c k F M rp q hM hk hF hr hrp hh
  refine ⟨j0, fun t => ?_⟩
  obtain ⟨m, hodd, phys, res⟩ := hj t
  have hard : (3^(c+11*q-1)*m) % 8 = 5 := by
    rw [show c+11*q-1 = c1+11*q by omega]
    exact hard_side c1 F G3 M rp q m hG h8 hres res
  exact ⟨⟨m, hodd, phys, hard⟩, fun P W hp hw below => row P W hp hw _ m phys res below⟩

/-- Every residual height h ≥ 54 carries a class of indices j modulo 2^(h − 54 + k),
k ≤ 12, of exact height h, on which the comparison at B(j) follows from the original
hypothesis below B(j), for every compatible weight and every invariant label. -/
theorem every_height (h : ℕ) (hh : 54 ≤ h) :
    ∃ j0 k : ℕ, k ≤ 12 ∧ ∀ t : ℕ,
      (∃ m : ℕ, Odd m ∧ crestResidualX13 (j0 + 2^(h-54+k)*t) = 2^h*m ∧
        (3^(h-1)*m) % 8 = 5) ∧
      ∀ (P : ℕ → Prop) (W : ℕ → ℕ), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingRaisedWeightCompatible W →
        TriplingAgreementBelowWith W P (residualParent13 (j0 + 2^(h-54+k)*t)) →
        (P (residualParent13 (j0 + 2^(h-54+k)*t)) ↔
          P (9*residualParent13 (j0 + 2^(h-54+k)*t)-1)) := by
  obtain ⟨c, q, hc1, hc2, rfl⟩ : ∃ c q, 2 ≤ c ∧ c ≤ 12 ∧ h = c+11*q :=
    ⟨h-11*((h-2)/11), (h-2)/11, by omega, by omega, by omega⟩
  interval_cases c
  · obtain ⟨j0, hj⟩ := cover 2 11 3 2048 245 q 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh
      (fun P W hp hw j m phys res below => row_zero hp hw j q m hh phys res below)
    exact ⟨j0, 11, by norm_num, hj⟩
  · obtain ⟨j0, hj⟩ := cover 3 9 9 512 397 q 2 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh
      (fun P W hp hw j m phys res below => row_one hp hw j q m hh phys res below)
    exact ⟨j0, 9, by norm_num, hj⟩
  · obtain ⟨j0, hj⟩ := cover 4 11 27 2048 93 q 3 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh
      (fun P W hp hw j m phys res below => row_two hp hw j q m hh phys res below)
    exact ⟨j0, 11, by norm_num, hj⟩
  · obtain ⟨j0, hj⟩ := cover 5 8 27 256 7 q 4 3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh
      (fun P W hp hw j m phys res below => row_three hp hw j q m hh phys res below)
    exact ⟨j0, 8, by norm_num, hj⟩
  · obtain ⟨j0, hj⟩ := cover 6 9 81 512 119 q 5 3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh
      (fun P W hp hw j m phys res below => row_four hp hw j q m hh phys res below)
    exact ⟨j0, 9, by norm_num, hj⟩
  · obtain ⟨j0, hj⟩ := cover 7 7 243 128 71 q 6 3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh
      (fun P W hp hw j m phys res below => row_five hp hw j q m hh phys res below)
    exact ⟨j0, 7, by norm_num, hj⟩
  · obtain ⟨j0, hj⟩ := cover 8 10 81 1024 711 q 7 27 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh
      (fun P W hp hw j m phys res below => row_six hp hw j q m hh phys res below)
    exact ⟨j0, 10, by norm_num, hj⟩
  · obtain ⟨j0, hj⟩ := cover 9 10 243 1024 455 q 8 27 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh
      (fun P W hp hw j m phys res below => row_seven hp hw j q m hh phys res below)
    exact ⟨j0, 10, by norm_num, hj⟩
  · obtain ⟨j0, hj⟩ := cover 10 12 729 4096 2263 q 9 27 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh
      (fun P W hp hw j m phys res below => row_eight hp hw j q m hh phys res below)
    exact ⟨j0, 12, by norm_num, hj⟩
  · obtain ⟨j0, hj⟩ := cover 11 10 2187 1024 1015 q 10 27 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh
      (fun P W hp hw j m phys res below => row_nine hp hw j q m hh phys res below)
    exact ⟨j0, 10, by norm_num, hj⟩
  · obtain ⟨j0, hj⟩ := cover 12 10 6561 1024 535 q 11 27 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh
      (fun P W hp hw j m phys res below => row_ten hp hw j q m hh phys res below)
    exact ⟨j0, 10, by norm_num, hj⟩

#print axioms solve
#print axioms heights
#print axioms hard_side
#print axioms cover
#print axioms every_height
end CollatzConjecture.TriplingClockThirteenFixedWidthHeights

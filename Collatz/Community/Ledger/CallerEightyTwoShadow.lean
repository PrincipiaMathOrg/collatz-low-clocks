import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-!
The callers 2-adically close to 82 are paid by five small odd helpers.

The caller 82 and its tripling partner 737 both reach 1, so a caller `82+2^94*n` and its
partner shadow them down to the trivial cycle: their labels are those of `1+3^52*n` and
`2+3^55*n`.  Around the trivial cycle `P (1+4*m) ↔ P (1+3*m)` holds for free, and a gate at the
odd helper `1+144*m` gives `P (1+81*m) ↔ P (1+162*m)`.  Five such gates join the two shadows.
For `n = 4^(i+2)*N` the helpers are `1+144*2^r*3^(50+i)*N`, `r < 5`: smaller than the caller by
a factor of at least `191*(4/3)^i`.
-/
namespace CollatzConjecture.CallerEightyTwoShadow
open Function TriplingNineStackedThree
open ThreeHeightSixGateCertificates
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

private theorem lab {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (f g : Form) (j : ℕ)
    (pos : 0 < f.constant) (precise : 2^j ∣ f.slope) (e : endpoint f j = g) (k : ℕ) :
    P (value f k) ↔ P (value g k) := by
  rw [← e]
  exact (endpoints_labels inv pos precise).1

private theorem cast {P : ℕ → Prop} {a b a' b' : ℕ} (h : P a ↔ P b) (ea : a = a')
    (eb : b = b') : P a' ↔ P b' := by
  subst ea
  subst eb
  exact h

/-- One turn of the trivial cycle. -/
theorem turn {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) :
    P (1+4*m) ↔ P (1+3*m) :=
  lab inv ⟨1,4⟩ ⟨1,3⟩ 2 (by decide) (by decide) (by decide +kernel) m

/-- `i` turns of the trivial cycle. -/
theorem turns {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (i m : ℕ), P (1+4^i*m) ↔ P (1+3^i*m)
  | 0, m => by simp
  | i+1, m => by
    have a : P (1+4^(i+1)*m) ↔ P (1+4^i*(3*m)) :=
      cast (turn inv (4^i*m)) (by ring) (by ring)
    have b : P (1+4^i*(3*m)) ↔ P (1+3^(i+1)*m) :=
      cast (turns inv i (3*m)) rfl (by ring)
    exact a.trans b

/-- A gate at the odd helper `1+144*m` doubles the offset from the trivial cycle. -/
theorem gate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (q : P (1+144*m) ↔ P (9*(1+144*m)-1)) : P (1+81*m) ↔ P (1+162*m) := by
  have a : P (1+144*m) ↔ P (1+81*m) :=
    lab inv ⟨1,144⟩ ⟨1,81⟩ 4 (by decide) (by decide) (by decide +kernel) m
  have b : P (8+1296*m) ↔ P (1+162*m) :=
    lab inv ⟨8,1296⟩ ⟨1,162⟩ 3 (by decide) (by decide) (by decide +kernel) m
  have e : 9*(1+144*m)-1 = 8+1296*m := by omega
  rw [e] at q
  exact a.symm.trans (q.trans b)

private theorem low : endpoint ⟨82,2^94⟩ 94 = ⟨1,3^52⟩ := by decide +kernel

private theorem high : endpoint (upper ⟨82,2^94⟩) 94 = ⟨2,3^55⟩ := by decide +kernel

/-- Every caller `82+2^94*(4^(i+2)*N)` agrees with its tripling partner as soon as the five
helpers `1+144*(2^r*(3^(50+i)*N))`, `r < 5`, do. -/
theorem near_82 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i N : ℕ)
    (buy : ∀ r, r < 5 → (P (1+144*(2^r*(3^(50+i)*N))) ↔ P (9*(1+144*(2^r*(3^(50+i)*N)))-1))) :
    P (82+2^94*(4^(i+2)*N)) ↔ P (9*(82+2^94*(4^(i+2)*N))-1) := by
  obtain ⟨l, h⟩ := endpoints_labels inv (f := ⟨82,2^94⟩) (j := 94) (k := 4^(i+2)*N)
    (by decide) (dvd_refl _)
  rw [low] at l
  rw [high] at h
  have l' : P (82+2^94*(4^(i+2)*N)) ↔ P (1+3^52*(4^(i+2)*N)) := l
  have r' : P (9*(82+2^94*(4^(i+2)*N))-1) ↔ P (2+3^55*(4^(i+2)*N)) := h
  have s1 : P (1+3^52*(4^(i+2)*N)) ↔ P (1+81*(2^0*(3^(50+i)*N))) :=
    cast (turns inv (i+2) (3^52*N)) (by ring) (by ring)
  have g : ∀ r, r < 5 →
      (P (1+81*(2^r*(3^(50+i)*N))) ↔ P (1+81*(2^(r+1)*(3^(50+i)*N)))) := fun r lt =>
    cast (gate inv (2^r*(3^(50+i)*N)) (buy r lt)) rfl (by ring)
  have s3 : P (1+81*(2^5*(3^(50+i)*N))) ↔ P (1+3^(i+2)*(2*3^54*N)) :=
    cast (turns inv 2 (162*(3^(50+i)*N))) (by ring) (by ring)
  have s2 : P (1+2*3^54*(4^(i+2)*N)) ↔ P (1+3^(i+2)*(2*3^54*N)) :=
    cast (turns inv (i+2) (2*3^54*N)) (by ring) rfl
  have u : P (1+2*3^54*(4^(i+2)*N)) ↔ P (2+3^55*(4^(i+2)*N)) :=
    lab inv ⟨1,2*3^54⟩ ⟨2,3^55⟩ 1 (by decide) (by decide +kernel) (by decide +kernel) _
  exact l'.trans (s1.trans ((g 0 (by omega)).trans ((g 1 (by omega)).trans
    ((g 2 (by omega)).trans ((g 3 (by omega)).trans ((g 4 (by omega)).trans
      (s3.trans (s2.symm.trans (u.trans r'.symm)))))))))

#print axioms near_82
end CollatzConjecture.CallerEightyTwoShadow

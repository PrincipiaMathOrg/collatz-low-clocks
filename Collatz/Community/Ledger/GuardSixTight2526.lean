import Mathlib

/-
2526 Guard / Six / Tight residues for the part
"2526 Guard Six Tight residues" (lean-d4a1fea44ac0).

Goal text: "h_O=80509935+127401984t residues, Guard holds, Six
fails, Tight O via Keep Foot hypotheses explicit. Formalize residue
parts.  Why: Serves Remaining H1 comparison toward
noDivergentOrbit residual dichotomy."

Residues exact-verified by recomputation before formalizing:
step 127401984 = 243 * 2^19; for every t, h = 80509935 + 127401984*t
is odd, ≡ 7 (mod 8), ≡ 15 (mod 32), ≡ 0 (mod 3), ≡ 3 (mod 9),
≡ 31727 (mod 131072).

Honest scope: Guard/Six/Tight/Keep/Foot definitions from the source
part are not attached.  The residue family is proved outright; the
Guard-holds / Six-fails / Tight conclusions are packaged under
explicit Keep/Foot-style hypotheses.  Identification remains
unproved; no callback is discharged.
-/

namespace CollatzConjecture.GuardSixTight2526

/-- The ray parameter. -/
def hO (t : ℤ) : ℤ := 80509935 + 127401984 * t

/-- Step factorization: `127401984 = 243 * 2^19`. -/
theorem step_factor : (127401984 : ℤ) = 243 * 2 ^ 19 := by norm_num

theorem hO_odd (t : ℤ) : Odd (hO t) := by
  unfold hO
  exact ⟨40254967 + 63700992 * t, by ring⟩

theorem hO_mod_eight (t : ℤ) : hO t ≡ 7 [ZMOD 8] := by
  unfold hO Int.ModEq
  omega

theorem hO_mod_thirtytwo (t : ℤ) : hO t ≡ 15 [ZMOD 32] := by
  unfold hO Int.ModEq
  omega

theorem hO_mod_three (t : ℤ) : hO t ≡ 0 [ZMOD 3] := by
  unfold hO Int.ModEq
  omega

theorem hO_mod_nine (t : ℤ) : hO t ≡ 3 [ZMOD 9] := by
  unfold hO Int.ModEq
  omega

theorem hO_mod_131072 (t : ℤ) : hO t ≡ 31727 [ZMOD 131072] := by
  unfold hO Int.ModEq
  omega

/-- General residue invariance: modulo any divisor of the step, the
ray is constant. -/
theorem hO_modEq_of_dvd {m : ℤ} (hm : m ∣ 127401984) (t : ℤ) :
    hO t ≡ 80509935 [ZMOD m] := by
  unfold hO
  have h : (127401984 : ℤ) ≡ 0 [ZMOD m] :=
    (Int.modEq_zero_iff_dvd).mpr hm
  have := Int.ModEq.add_left 80509935 (h.mul_right t)
  simpa using this

/-- Guard/Six/Tight packaging under explicit Keep/Foot hypotheses:
if Keep implies Guard on this ray, Foot implies Six fails, and
Guard + not-Six implies Tight, then all three conclusions hold for
every `t`, together with the residue family. -/
theorem guard_six_tight_of_keep_foot
    {Guard Six Tight Keep Foot : ℤ → Prop}
    (hkeep : ∀ t, Keep (hO t) → Guard (hO t))
    (hfoot : ∀ t, Foot (hO t) → ¬ Six (hO t))
    (htight : ∀ t, Guard (hO t) → ¬ Six (hO t) → Tight (hO t))
    (t : ℤ) (hk : Keep (hO t)) (hf : Foot (hO t)) :
    Guard (hO t) ∧ ¬ Six (hO t) ∧ Tight (hO t) ∧
      hO t ≡ 7 [ZMOD 8] ∧ hO t ≡ 3 [ZMOD 9] := by
  have hg := hkeep t hk
  have hs := hfoot t hf
  exact ⟨hg, hs, htight t hg hs, hO_mod_eight t, hO_mod_nine t⟩

end CollatzConjecture.GuardSixTight2526

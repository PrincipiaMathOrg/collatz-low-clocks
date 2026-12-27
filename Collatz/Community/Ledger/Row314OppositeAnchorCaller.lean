import Collatz.Community.Ledger.Row314OppositeAnchorSixDonor
namespace CollatzConjecture.Row314OppositeAnchorCaller
open ThreeHeightSixGateCertificates
open Row314MiddleFootprints (SixDonor)
open Row314OppositeAnchorSixDonor (miss caller_edge receiver)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

/-- The forced caller `b = 1300402+1119744 t` lies on the ray `b₀ + 2^148·3^7 k`:
the gate equation forces `t ≡ 99951423333987370333148104779007145334018 (mod 2^139)`. -/
theorem caller_ray {b w : ℕ} (e : Row314CarrySix.Edge b (23840394310450+9*2^160*w)) :
    ∃ k t, b = 1300402+1119744*t ∧
      b = 111920006569692354006320591437664576944895951794 + 2^148*3^7*k := by
  obtain ⟨t, rfl, ht⟩ := caller_edge e
  have e1 : 18874368*(6561*t) = 18874368*1255490 + (18874368*2^139)*w := by
    rw [show (9*2^160:ℕ) = 18874368*2^139 by norm_num] at ht
    generalize (18874368*2^139:ℕ)*w = X at ht ⊢
    omega
  have h0 : 18874368*(6561*t) ≡ 18874368*1255490 [MOD 18874368*2^139] := by
    unfold Nat.ModEq
    rw [e1, Nat.add_mul_mod_self_left]
  have h1 : 6561*t ≡ 1255490 [MOD 2^139] := Nat.ModEq.mul_left_cancel' (by norm_num) h0
  have h2 : 283390433002208612166672841180011757439585*6561*t ≡
      283390433002208612166672841180011757439585*1255490 [MOD 2^139] := by
    rw [mul_assoc]; exact h1.mul_left _
  have hu : 283390433002208612166672841180011757439585*6561 ≡ 1 [MOD 2^139] := by
    unfold Nat.ModEq; decide +kernel
  have hl : 283390433002208612166672841180011757439585*1255490 ≡
      99951423333987370333148104779007145334018 [MOD 2^139] := by
    unfold Nat.ModEq; decide +kernel
  have hm := hu.mul_right t
  rw [one_mul] at hm
  have h3 : t % 2^139 = 99951423333987370333148104779007145334018 % 2^139 :=
    hm.symm.trans (h2.trans hl)
  have ht' : t = 99951423333987370333148104779007145334018 + 2^139*(t/2^139) := by
    have d := Nat.mod_add_div t (2^139)
    rw [h3, Nat.mod_eq_of_lt (by norm_num)] at d
    exact d.symm
  generalize t/2^139 = k at ht'
  subst ht'
  exact ⟨k, _, rfl, by ring⟩

theorem selected (t : ℕ) :
    Row314SixWithoutFive.Selected ((1300402+1119744*t-946)/4608) := by
  have e : (1300402+1119744*t-946)/4608 = 39+243*(t+1) := by omega
  rw [e]
  exact .of0 (.ray243_39 _)

theorem images_miss (k : ℕ) :
    ¬ Row314TwoFamilyLower.SixImages (111920006569692354006320591437664576944895951794 + 2^148*3^7*k) := by
  have all : ∀ b, Row314TwoFamilyLower.SixImages b → ∀ k,
      b ≠ 111920006569692354006320591437664576944895951794 + 2^148*3^7*k := by
    intro b h k
    cases h <;> exact fun e => miss (by decide +kernel) e.symm
  exact fun h => all _ h k rfl

theorem edge_miss (a k : ℕ) :
    ¬ Row314CarrySix.Edge a (111920006569692354006320591437664576944895951794 + 2^148*3^7*k) := by
  intro e
  obtain ⟨f, gs, reg, g, hg, t, -, hc⟩ := e
  have key : ∀ g ∈ gs,
      111920006569692354006320591437664576944895951794 % Nat.gcd g.form.slope (2^148*3^7) ≠
      g.form.constant % Nat.gcd g.form.slope (2^148*3^7) := by
    cases reg <;> decide +kernel
  exact miss (key g hg) hc

theorem one_miss (k : ℕ) :
    ¬ Row314TwoFamilyIndependentOne.SixDonor
      (111920006569692354006320591437664576944895951794 + 2^148*3^7*k) := by
  rintro ⟨-, rs, used, r, hr, s, hs⟩
  have key : ∀ r ∈ rs,
      111920006569692354006320591437664576944895951794 % Nat.gcd r.gate.form.slope (2^148*3^7) ≠
      r.gate.form.constant % Nat.gcd r.gate.form.slope (2^148*3^7) := by
    cases used <;> decide +kernel
  exact miss (key r hr) hs

/-- No `CheapSix` helper lies on the forced caller ray. -/
theorem not_cheap (k : ℕ) :
    ¬ Row314TwoFamilyIndependentFootprints.CheapSix
      (111920006569692354006320591437664576944895951794 + 2^148*3^7*k) := by
  rintro (one | ⟨-, a, e⟩ | img)
  · exact one_miss k one
  · exact edge_miss a k e
  · exact images_miss k img

/-- The opposite-anchor caller `B(w)` is never a SixDonor. -/
theorem caller (w : ℕ) : ¬ SixDonor (23840394310450+9*2^160*w) := by
  rintro ⟨b, early, e⟩
  obtain ⟨k, t, hb, hk⟩ := caller_ray e
  rcases early with cheap | unsel
  · rw [hk] at cheap
    exact not_cheap k cheap
  · rw [hb] at unsel
    exact unsel (selected t)

/-- The part's target: SixDonor is empty on both the opposite-anchor caller and receiver. -/
theorem sixDonor_empty (w : ℕ) :
    ¬ SixDonor (23840394310450+9*2^160*w) ∧ ¬ SixDonor (23840394310450+2^134*3^15*w) :=
  ⟨caller w, receiver w⟩

#print axioms caller
#print axioms sixDonor_empty
end CollatzConjecture.Row314OppositeAnchorCaller

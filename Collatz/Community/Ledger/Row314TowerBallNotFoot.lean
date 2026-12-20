import Collatz.Community.Ledger.Row314TowerTwoHelperEmpty
import Collatz.Community.Ledger.Row314MiddleFootprints

/-! # The h = −1 tower Floor balls are not Foot and have no SixDonor (part (a))

Part (a) of lean-e892e238ad68 (data of @mali, n-cc230d0d92 §1–§3). For `k ≥ 43`, `u ≥ 1`,
`g = 2^k u` in one of the five 3-adic balls `302429 mod 3^13`, `12169352 mod 3^16`,
`9952787 mod 3^17`, `13498949 mod 3^17`, `961825673 mod 3^19`, and `c = 82 + 288 (g − 1)`:
* `not_foot`: `¬ Row314FootRank.Foot c`;
* `not_edge`: no `Row314CarrySix.Edge b c` at all, hence `not_six_donor`:
  `¬ Row314MiddleFootprints.SixDonor c`.

Method: write `g = 2^43 (z+1)`, so `c = A + M z` with `A = 288·2^43 − 206`, `M = 288·2^43`, and
the ball becomes a class of `z` mod `3^j`. Per gate `(C, S)`, `checkN` decides that either
`A ≢ C (mod gcd(S, M))`, or the verified solution class `r mod N` (`N = Q / gcd(Q, M)`, `Q` the
3-part of `S`) disagrees with every ball modulo `gcd(N, 3^j)`; `soundN` turns this into
`¬ (c ≡ C mod S)`. The check is run on every `CompanionBook` and every `CarrySix.Book`
constructor by `cases … <;> decide +kernel`.
-/

namespace CollatzConjecture.Row314TowerBallNotFoot
open ThreeHeightSixGateCertificates (Gate value)
open Row314TowerTwoHelperEmpty (Q3 NN sol InClass)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Negative per-gate test: no `z` in a class of `T` has `A + M z ≡ C (mod S)`. -/
def checkN (A M e : ℕ) (T : List (ℕ × ℕ)) (g : Gate) : Bool :=
  decide (A % Nat.gcd g.form.slope M ≠ g.form.constant % Nat.gcd g.form.slope M) ||
    (decide (0 < Q3 g.form.slope ∧ g.form.slope % Q3 g.form.slope = 0 ∧
        (A + M * sol A M e g.form.slope g.form.constant) % Q3 g.form.slope =
          g.form.constant % Q3 g.form.slope) &&
      T.all (fun x => decide (x.1 < 3^x.2 ∧
        sol A M e g.form.slope g.form.constant % Nat.gcd (NN g.form.slope M) (3^x.2) ≠
          x.1 % Nat.gcd (NN g.form.slope M) (3^x.2))))

theorem soundN {A M e : ℕ} {T : List (ℕ × ℕ)} {g : Gate} (ok : checkN A M e T g = true) (z : ℕ)
    (cls : InClass T z) : (A + M*z) % g.form.slope ≠ g.form.constant % g.form.slope := by
  intro eq
  unfold checkN at ok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with bad | ⟨⟨qpos, qdvd, hr⟩, hl⟩
  · apply bad
    have gS : Nat.gcd g.form.slope M ∣ g.form.slope := Nat.gcd_dvd_left _ _
    have gM : Nat.gcd g.form.slope M ∣ M := Nat.gcd_dvd_right _ _
    have h1 : (A + M*z) % Nat.gcd g.form.slope M = g.form.constant % Nat.gcd g.form.slope M := by
      rw [← Nat.mod_mod_of_dvd (A + M*z) gS, eq, Nat.mod_mod_of_dvd _ gS]
    obtain ⟨k, hk⟩ := gM
    have hm : M*z = Nat.gcd g.form.slope M * (k*z) := by rw [← Nat.mul_assoc, ← hk]
    have h2 : (A + M*z) % Nat.gcd g.form.slope M = A % Nat.gcd g.form.slope M := by
      rw [hm, Nat.add_mul_mod_self_left]
    rw [h2] at h1
    exact h1
  · obtain ⟨x, mem, hx⟩ := cls
    have hx' := of_decide_eq_true (List.all_eq_true.mp hl x mem)
    obtain ⟨xlt, sep⟩ := hx'
    apply sep
    have dS : Q3 g.form.slope ∣ g.form.slope := Nat.dvd_of_mod_eq_zero qdvd
    have e1 : (A + M*z) % Q3 g.form.slope = g.form.constant % Q3 g.form.slope := by
      rw [← Nat.mod_mod_of_dvd (A + M*z) dS, eq, Nat.mod_mod_of_dvd _ dS]
    have e2 : A + M*z ≡ A + M*sol A M e g.form.slope g.form.constant [MOD Q3 g.form.slope] :=
      e1.trans hr.symm
    have e4 := Nat.ModEq.cancel_left_div_gcd qpos (Nat.ModEq.add_left_cancel' A e2)
    have e5 : z ≡ sol A M e g.form.slope g.form.constant
        [MOD Nat.gcd (NN g.form.slope M) (3^x.2)] :=
      Nat.ModEq.of_dvd (Nat.gcd_dvd_left _ _) e4
    have e6 : z ≡ x.1 [MOD Nat.gcd (NN g.form.slope M) (3^x.2)] := by
      have : z ≡ x.1 [MOD 3^x.2] := by
        unfold Nat.ModEq; rw [hx, Nat.mod_eq_of_lt xlt]
      exact Nat.ModEq.of_dvd (Nat.gcd_dvd_right _ _) this
    exact e5.symm.trans e6

/-- `A = 288·2^43 − 206`, `M = 288·2^43`. -/
abbrev A0 : ℕ := 2533274790395698
abbrev M0 : ℕ := 2533274790395904

/-- The five balls in the coordinate `z` with `g = 2^43 (z+1)`. -/
def balls : List (ℕ × ℕ) :=
  [(1128807, 13), (24361479, 16), (118437633, 17), (108652014, 17), (913344948, 19)]

theorem foot_books : ∀ gs, Row314FootRank.CompanionBook gs → gs.all (checkN A0 M0 48 balls) = true := by
  intro gs b
  cases b <;> decide +kernel

theorem edge_books : ∀ f gs, Row314CarrySix.Book f gs → gs.all (checkN A0 M0 48 balls) = true := by
  intro f gs b
  cases b <;> decide +kernel

theorem not_foot_z (z : ℕ) (cls : InClass balls z) : ¬ Row314FootRank.Foot (A0 + M0*z) := by
  rintro ⟨gs, book, g, mem, eq⟩
  exact soundN (List.all_eq_true.mp (foot_books gs book) g mem) z cls eq

theorem not_edge_z (z : ℕ) (cls : InClass balls z) (b : ℕ) :
    ¬ Row314CarrySix.Edge b (A0 + M0*z) := by
  rintro ⟨f, gs, book, g, mem, t, _, ec⟩
  apply soundN (List.all_eq_true.mp (edge_books f gs book) g mem) z cls
  rw [ec]
  unfold value
  exact Nat.add_mul_mod_self_left _ _ _

/-! ## Back to `g = 2^k u` -/

/-- The five balls in the coordinate `g`. -/
def gBalls : List (ℕ × ℕ) :=
  [(302429, 13), (12169352, 16), (9952787, 17), (13498949, 17), (961825673, 19)]

private theorem class_shift (z : ℕ) (hg : InClass gBalls (2^43*(z+1))) : InClass balls z := by
  obtain ⟨x, mem, hx⟩ := hg
  have pairs : ∀ x ∈ gBalls, ∃ y ∈ balls, y.2 = x.2 ∧ y.1 < 3^y.2 ∧
      (2^43*(y.1+1)) % 3^x.2 = x.1 ∧ Nat.gcd (3^x.2) (2^43) = 1 := by decide +kernel
  obtain ⟨y, ymem, e2, ylt, ey, cop⟩ := pairs x mem
  refine ⟨y, ymem, ?_⟩
  have m1 : 2^43*(z+1) ≡ 2^43*(y.1+1) [MOD 3^x.2] := by
    unfold Nat.ModEq; rw [hx, ey]
  have m2 := Nat.ModEq.cancel_left_div_gcd (pow_pos (by decide) _) m1
  rw [cop, Nat.div_one] at m2
  have m3 : z ≡ y.1 [MOD 3^x.2] := Nat.ModEq.add_right_cancel' 1 m2
  unfold Nat.ModEq at m3
  rw [← e2] at m3
  rw [m3, Nat.mod_eq_of_lt ylt]

private theorem chart {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) :
    ∃ z, 2^k*u = 2^43*(z+1) ∧
      82 + 288*(2^k*u - 1) = 2533274790395698 + 2533274790395904*z := by
  have hp : 2^k*u = 2^43*(2^(k-43)*u) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have pos : 0 < 2^(k-43)*u := Nat.mul_pos (pow_pos (by decide) _) hu
  obtain ⟨v, hv⟩ : ∃ v, 2^(k-43)*u = v + 1 := ⟨2^(k-43)*u - 1, by omega⟩
  refine ⟨v, ?_, ?_⟩
  · rw [hp, hv]
  · rw [hp, hv, show (2:ℕ)^43 = 8796093022208 by norm_num]
    omega

/-- (a) On the five balls, `c = 82 + 288 (g − 1)` is not Foot. -/
theorem not_foot {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    ¬ Row314FootRank.Foot (82 + 288*(2^k*u - 1)) := by
  obtain ⟨z, eg, ec⟩ := chart hk hu
  rw [eg] at hg
  rw [ec]
  exact not_foot_z z (class_shift z hg)

/-- (a) No `CarrySix.Edge` ends at `c`. -/
theorem not_edge {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) (b : ℕ) :
    ¬ Row314CarrySix.Edge b (82 + 288*(2^k*u - 1)) := by
  obtain ⟨z, eg, ec⟩ := chart hk hu
  rw [eg] at hg
  rw [ec]
  exact not_edge_z z (class_shift z hg) b

/-- (a) Hence `c` has no SixDonor. -/
theorem not_six_donor {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    ¬ Row314MiddleFootprints.SixDonor (82 + 288*(2^k*u - 1)) := by
  rintro ⟨b, _, edge⟩
  exact not_edge hk hu hg b edge

#print axioms not_foot
#print axioms not_edge
#print axioms not_six_donor
end CollatzConjecture.Row314TowerBallNotFoot

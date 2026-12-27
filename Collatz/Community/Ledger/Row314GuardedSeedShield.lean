import Collatz.Community.Ledger.Thin43Transport

set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

namespace CollatzConjecture.Row314GuardedSeedShield

open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314ConditionalInterior (Registered Transition)
open Row314FootInterior (Receipt)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)

abbrev B (t : ℕ) := 82+4831838208*t

private theorem parent_bridge (t : ℕ) : parent (2^24*t)=B t := by
  show 82+288*(2^24*t) = 82+4831838208*t
  omega

private theorem registered_avoids {f : Form} {rs : List Receipt} (hit : Registered f rs) :
    rs.all (fun r => decide (Avoids r.gate.form.constant r.gate.form.slope 4831838208 82)) = true := by
  cases hit <;> decide +kernel

private theorem no_transition {b t : ℕ} : ¬Transition b (B t) := by
  rintro ⟨_,f,rs,registered,r,member,w,_,endpoint⟩
  have avoid := of_decide_eq_true (List.all_eq_true.mp (registered_avoids registered) r member)
  apply avoids_at avoid w
  change value r.gate.form w % 4831838208 = 82
  rw [←endpoint]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem no_direct {t : ℕ} : ¬Row314RepriceLower.DirectImages (B t) := by
  have no_match {y : ℕ} (res : y%4831838208=82)
      (hit : Row314RepriceLower.DirectImages y) : False := by
    cases hit <;> exact avoids_at (by decide +kernel) _ res
  exact no_match (Nat.add_mul_mod_self_left _ _ _)

/-- The complete projected CarrySix targets for this bridge. -/
def carryRays : List (ℕ × ℕ) :=
  [(831325,14348907),(1415042,4782969),(1713415,4782969),(5614294,14348907),
   (9112445,14348907),(14117350,14348907),(71981239,129140163)]

def InCarryRay (t : ℕ) : Prop := ∃ ray ∈ carryRays, t%ray.2=ray.1

private def Matches (f : Form) (ray : ℕ × ℕ) : Prop :=
  9*ray.2 ∣ f.slope ∧ f.constant % (9*ray.2) = B ray.1 % (9*ray.2)

private instance (f : Form) (ray : ℕ × ℕ) : Decidable (Matches f ray) := by
  unfold Matches
  infer_instance

private def Checked (f : Form) : Prop := Avoids f.constant f.slope 4831838208 82 ∨
  carryRays.any (fun ray => decide (Matches f ray)) = true

private instance (f : Form) : Decidable (Checked f) := by unfold Checked; infer_instance

private theorem carry_classified {f : Form} {gs : List Gate} (book : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (Checked g.form)) = true := by
  cases book <;> decide +kernel

private theorem on_matching_ray {f : Form} {ray : ℕ × ℕ} {t w : ℕ}
    (mem : ray ∈ carryRays) (hitRay : Matches f ray) (address : B t = value f w) :
    t%ray.2=ray.1 := by
  obtain ⟨r,m⟩ := ray
  have cop : Nat.gcd m 536870912 = 1 ∧ r < m := by
    simp only [carryRays,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with equal|equal|equal|equal|equal|equal|equal <;>
      rcases equal with ⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨q,slope⟩ := hitRay.1
  have eq : B t ≡ B r [MOD 9*m] := by
    change B t % (9*m) = B r % (9*m)
    rw [address]
    change (f.constant+f.slope*w) % (9*m) = B r % (9*m)
    rw [slope,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    exact hitRay.2
  have removed := Nat.ModEq.add_left_cancel' 82 eq
  change 4831838208*t ≡ 4831838208*r [MOD 9*m] at removed
  rw [show (4831838208:ℕ)=9*536870912 by decide,Nat.mul_assoc,Nat.mul_assoc] at removed
  have scaled := Nat.ModEq.mul_left_cancel' (by decide : (9:ℕ)≠0) removed
  have projected := Nat.ModEq.cancel_left_of_coprime cop.1 scaled
  change t % m = r % m at projected
  exact projected.trans (Nat.mod_eq_of_lt cop.2)

private theorem in_carry_ray_of_edge {b t : ℕ} (edge : Row314CarrySix.Edge b (B t)) :
    InCarryRay t := by
  obtain ⟨f,gs,book,g,member,w,_,address⟩ := edge
  rcases of_decide_eq_true (List.all_eq_true.mp (carry_classified book) g member) with avoid|listed
  · exfalso
    apply avoids_at avoid w
    change value g.form w % 4831838208 = 82
    rw [←address]
    exact Nat.add_mul_mod_self_left _ _ _
  · obtain ⟨ray,mem,verified⟩ := List.any_eq_true.mp listed
    exact ⟨ray,mem,on_matching_ray mem (of_decide_eq_true verified) address⟩

/-- Every actual Shield at the guarded binary bridge survives one of seven
    explicit necessary ternary congruences. -/
theorem in_carry_ray_of_shield {t : ℕ} (hit : Shield (B t)) : InCarryRay t := by
  cases hit with
  | seed _ source =>
    rcases source with direct | ⟨b,_,edge⟩
    · exact (no_direct direct).elim
    · exact in_carry_ray_of_edge edge
  | next _ step => exact (no_transition step).elim

/-- The projected Shield rays all have parameter coprime to three. -/
theorem no_shield_of_three_dvd {t : ℕ} (triple : 3∣t) : ¬Shield (B t) := by
  intro shield
  obtain ⟨⟨r,m⟩,mem,eq⟩ := in_carry_ray_of_shield shield
  have ray : 3∣m ∧ r%3≠0 := by
    simp only [carryRays,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with equal|equal|equal|equal|equal|equal|equal <;>
      rcases equal with ⟨rfl,rfl⟩ <;> decide +kernel
  apply ray.2
  change t % m = r at eq
  rw [←eq,Nat.mod_mod_of_dvd _ ray.1,Nat.mod_eq_zero_of_dvd triple]

/-- The original source requires Shield or Mark, so eliminating both requires
    no orbit information and no additional binary divisibility. -/
theorem not_source_of_three_dvd_of_unmarked {t : ℕ} (triple : 3∣t)
    (unmarked : ¬Thin43Transport.Mark (B t)) : ¬Source (2^24*t) := by
  intro source
  have shield := (Thin43Transport.source_price source (by rwa [parent_bridge])).1
  rw [parent_bridge] at shield
  exact no_shield_of_three_dvd triple shield

#print axioms in_carry_ray_of_shield

#print axioms no_shield_of_three_dvd
#print axioms not_source_of_three_dvd_of_unmarked
end CollatzConjecture.Row314GuardedSeedShield

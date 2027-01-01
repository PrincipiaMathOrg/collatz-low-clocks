import Collatz.Community.Ledger.Row314Ray29MultiplierScreen

namespace CollatzConjecture.Row314Ray29SignedPowers

open CollatzSequentialRay (ray29)
open CollatzCompletionExponent (Model)
open CollatzRay29ClockWitness (Schedule beforeEach ray29_first_forty_three)
open Row314RayFirstFailureCriteria (Goals)

set_option exponentiation.threshold 10000
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

private def width (hs : List ℕ) : ℕ := hs.sum + hs.length

private def mask : List ℕ → ℕ
  | [] => 0
  | h :: hs => 2^h ||| (mask hs <<< (h+1))

private theorem schedule_bit {E : ℕ} (m : Model ray29 E) (hs : List ℕ) (t i : ℕ)
    (sched : Schedule ray29 t hs) (inside : i < width hs) :
    E.testBit (t+i+1) = (mask hs).testBit i := by
  induction hs generalizing t i with
  | nil => simp [width] at inside
  | cons h hs ih =>
    obtain ⟨early, hit, tail⟩ := sched
    rw [mask, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_shiftLeft]
    by_cases lt : i < h
    · have no := early i lt
      have bit := Bool.eq_false_iff.mpr (fun yes => no ((m.2 (t+i)).mp yes))
      simp [bit, show h ≠ i by omega, show ¬i ≥ h+1 by omega]
    · by_cases eq : i = h
      · subst i
        simp [(m.2 (t+h)).mpr hit]
      · have step : h+1 ≤ i := by omega
        have hsub : i-(h+1) < width hs := by
          simp [width] at inside ⊢
          omega
        have r := ih (t+h+1) (i-(h+1)) tail hsub
        have clock : t+h+1+(i-(h+1))+1 = t+i+1 := by omega
        simpa [clock, show h ≠ i by omega, step] using r

private def observed : ℕ := mask beforeEach / 2^257

/-- The 43 certified physical completions determine 9,907 normalized bits. -/
private theorem prefix_eq {E : ℕ} (m : Model ray29 E) :
    (E/2^258) % 2^9907 = observed := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases small : i < 9907
  · rw [show decide (i<9907) = true by simp [small], Bool.true_and]
    change (E / 2^258).testBit i = (mask beforeEach / 2^257).testBit i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have stop : width beforeEach = 10164 := by decide +kernel
    have h := schedule_bit m beforeEach 0 (i+257) ray29_first_forty_three (by omega)
    simpa only [Nat.zero_add, Nat.add_assoc] using h
  · have bound : observed < 2^9907 := by decide +kernel
    have cmp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9907 ≤ i by omega)
    simp [small, Nat.testBit_lt_two_pow (lt_of_lt_of_le bound cmp)]

private def residue : ℕ := 0x6ea9ba95e065456a7b9095c1c52f8f8ae2ed22c900e6b4808a341da96006ccd97800cf8720a799809ad5b8a22e4c7a863a9f9e19c6561c68eeaa21f3d0acd0c7cc4729b2e0e570af450980bfc11b384d84e69431ef858834dc142cea5214b0c3ae923d765fb52187f2de05ad2e77c282e1c6a61989c0aa7eb8c9802107495f9db423b1f1c5dc27a722f15b35462f3053c988d57829e5c241660f6b4648ba098a72e7c0d9ff969a02ff2b741b4b43801bf86f6961ddff3c493fc5fa6283d4a9c67c4848d0cdc426b651bf665bdf53fa7777359558c2637081d62e66bbc2e886b2461058c23fc8a1a4d70dcb9e3b65524e9ebff065516fe6e299b33aaf9211f1ddf6e60a787b9431ec73f6e3df31cbccb88028274d53ec6737397d2f5826a7897c8e7fd5e68f9708dc692670ad31588fa4be5442f47c0d07727f3cfc46139ab19dcd2c386dce61bf83afda314374fe42ba61df719834abf083cdff208f0fd9492bc7ca1247b3ce973332c7c28fb85e2daf8554e950ea4515069738863f3afe7e43cc82bab43e405fda26bcce3017624ab0c419b8d12bd2a695f8ee5092f14dce495548220b2c2f8735a1f3d7e320f032aba53ce2f620a5b3908d0ae0b45e894ffb42064d7bc754cbef334ffebd3dd972e51ebe2bba134b82a817d41708fde0bc02ac0c57f8294c36580e99e053e3a33cab7f0d8220a304546fd7d212a253f3add1da7e067eebd9b506cc50a97acb915a25f413b20e70a7b62a50c636f184fab20ca7842933d33bfcfe29ccdf503d54036d449cd9a39e3516f7e58c59337c92144c06a4fd46b76ca1e588a07988a57da69fda1d24bd3aff0cb2dc8157c972feaac33163b78df10dbc104061c92569220048f9c14b1f0ed62a02a8452494493e50094e9ed3b3e874069301daea0200ba1eda45bb391d9f4c7082510300f556a9834c749c41dd01fd166e6c067a1c6a39d5441d28f271933738fd3033da4e9462208e2e4df02984c5f75f7ee5e588f39e2f1bfe440f7fa418d8d4b108647e68f0ea16dbc5ab03b03b33d2e9945f3b1db0ec71525fb5ed77696b79056c0bc7cdf459cd4c350e40dd00b57b8a07dc2040e79eb5a4a340c83aaf47a3aa8c7f333060684c2338e660044601fecb2bcaa79f6b5708c2ea1084d4b3aec0e61ea445d10b70cf3ac27cad7f1e84845e442f90653f07346bdcc14006ec844fe1626fff7625b8c2e8993d4c198d2f7186267140c1ed074bcd210ad80079636c37ddfff4a1d6888eda3d6a3446cd34c3847c8f4c17ff9744714b9fffffc504453aa167b02a9c3bdd1309cc80a9b00058001fb23000001391dc818005bc7e2239417489586f632fffb8c0000f0ffffffc2b423000001dc13e432f85c213a08da000367ffff050000000002ebffffff417414efffe13f04f81afffda40000ff00000000000a0000002f85f0ffffff40bc06ef00014ffffefffffffffffffbfffffffffe0a0000005f82fa07ffffc0000100000000000000fffffffffff9ffffffe03e050000002fffff000000000000000000000000030000000000fbffffffe00000ffffffffffffffffffffffffff0000000000030000000ffffefffffffffffffffffffffffffffffffffffffe00000000000100000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffff

private theorem drop_mod {M x a b : ℕ} (zero : a%M=0) : (x+a*b)%M=x%M := by
  rw [Nat.add_mod, Nat.mul_mod, zero]
  simp

private theorem fixed_residue {E n k : ℕ} (m : Model ray29 E) (positive : 0<n)
    (power : n*(E/2^258)+1=2^k) : n % 2^9907 = residue := by
  let A := E / 2^258
  change n*A+1=2^k at power
  have congr : A % 2^9907 = observed := prefix_eq m
  have plarge : 2^9906 ≤ observed := by decide +kernel
  have large : 2^9906 ≤ A := plarge.trans (congr ▸ Nat.mod_le A (2^9907))
  have Ale : A ≤ n*A := by simpa using Nat.mul_le_mul_right A (show 1≤n by omega)
  have exp : 9907 ≤ k := by
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0<2) (show k≤9906 by omega)
    omega
  have zero : (n*A+1) % 2^9907 = 0 := by
    rw [power]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 exp)
  have z : (n*observed+1) % 2^9907 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, congr] at zero
    simpa only [Nat.add_mod (n*observed) 1, Nat.mul_mod n observed,
      Nat.mod_eq_of_lt (show observed < 2^9907 by decide +kernel)] using zero
  have inverse : (observed*residue+1) % 2^9907 = 0 := by decide +kernel
  have ringeq : n+(n*observed+1)*residue = residue+(observed*residue+1)*n := by ring
  have equ := congrArg (fun x : ℕ => x % 2^9907) ringeq
  change (n+(n*observed+1)*residue)%2^9907 = (residue+(observed*residue+1)*n)%2^9907 at equ
  rw [drop_mod z, drop_mod inverse] at equ
  exact equ.trans (Nat.mod_eq_of_lt (by decide +kernel))

/-- Unsigned portion of a signed binary expression; repetitions are allowed. -/
def total (xs : List ℕ) : ℕ := (xs.map fun u => 2^u).sum

private def remainder (M : ℕ) (xs : List ℕ) : ℕ :=
  (xs.map fun u => (2^u)%M).sum

private theorem total_mod (xs : List ℕ) (M : ℕ) :
    total xs % M = remainder M xs % M := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    change (2^u+total xs)%M=(2^u%M+remainder M xs)%M
    rw [Nat.add_mod (2^u) (total xs), ih, Nat.add_mod (2^u%M) (remainder M xs), Nat.mod_mod]

private theorem gap_bound (xs : List ℕ) (i : ℕ)
    (empty : ∀ u ∈ xs, u/13 ≠ i) :
    remainder (2^(13*(i+1))) xs ≤ xs.length * 2^(13*i) := by
  induction xs with
  | nil => simp [remainder]
  | cons u xs ih =>
    have ne := empty u (by simp)
    have tail := ih (fun v hv => empty v (by simp [hv]))
    have term : (2^u) % 2^(13*(i+1)) ≤ 2^(13*i) := by
      by_cases small : u ≤ 13*i
      · exact (Nat.mod_le _ _).trans (Nat.pow_le_pow_right (by decide) small)
      · have high : 13*(i+1) ≤ u := by omega
        simp [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 high)]
    change (2^u)%2^(13*(i+1)) + remainder (2^(13*(i+1))) xs ≤ (xs.length+1)*2^(13*i)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private def fits (i : ℕ) : Prop :=
  528 * 2^(13*i) < residue % 2^(13*(i+1)) ∧
  residue % 2^(13*(i+1)) + 528*2^(13*i) < 2^(13*(i+1))

private instance (i : ℕ) : Decidable (fits i) := inferInstanceAs (Decidable (_ ∧ _))

private def bands : Finset ℕ := (Finset.range 762).filter fits

private theorem many : 529 ≤ bands.card := by decide +kernel

/-- Every signed-power representation of an actual passing multiplier has
at least 529 summands, without a bound on their positions. -/
theorem cost {E n k : ℕ} (model : Model ray29 E) (positive : 0<n)
    (power : n*(E/2^258)+1=2^k)
    (plus minus : List ℕ) (rep : n+total minus=total plus) :
    529 ≤ plus.length + minus.length := by
  by_contra! small
  have hr := fixed_residue model positive power
  let digits := ((plus++minus).map (fun u => u/13)).toFinset
  have used : bands ⊆ digits := by
    intro i hi
    obtain ⟨lim,lo,upper⟩ := Finset.mem_filter.mp hi
    have idx : i < 762 := Finset.mem_range.mp lim
    let M := 2^(13*(i+1))
    let C := 528*2^(13*i)
    have agree : n % M = residue % M := by
      have dv : M ∣ 2^9907 := Nat.pow_dvd_pow 2 (by omega)
      simpa only [Nat.mod_mod_of_dvd _ dv] using congrArg (fun x : ℕ => x % M) hr
    by_contra absent
    have noexp (u : ℕ) (hu : u ∈ plus ++ minus) : u/13 ≠ i := by
      intro eq
      apply absent
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,eq⟩)
    have bp : remainder M plus ≤ C :=
      (gap_bound plus i (fun u h => noexp u (List.mem_append_left _ h))).trans
        (Nat.mul_le_mul_right _ (by omega))
    have bm : remainder M minus ≤ C :=
      (gap_bound minus i (fun u h => noexp u (List.mem_append_right _ h))).trans
        (Nat.mul_le_mul_right _ (by omega))
    change C < residue % M at lo
    change residue % M + C < M at upper
    have calcmod := congrArg (fun x : ℕ => x%M) rep
    change (n+total minus)%M=total plus%M at calcmod
    rw [Nat.add_mod, agree, total_mod minus, total_mod plus,
      Nat.mod_eq_of_lt (show remainder M minus < M by omega),
      Nat.mod_eq_of_lt (show remainder M plus < M by omega),
      Nat.mod_eq_of_lt (show residue%M+remainder M minus < M by omega)] at calcmod
    omega
  have hc := Finset.card_le_card used
  have hd : digits.card ≤ plus.length + minus.length := by
    simpa [digits] using List.toFinset_card_le ((plus++minus).map (fun u => u/13))
  exact (Nat.not_lt_of_ge (many.trans (hc.trans hd))) small

/-- A 528-summand supply on every hypothetical original finite history gives
both original goals. -/
theorem goals_of_budget (supply : ∀ E, Model ray29 E → ∃ (n j : ℕ) (plus minus : List ℕ),
    0<n ∧ n*(E/2^258)+1=4^j ∧ n+total minus=total plus ∧
    plus.length+minus.length≤528) : Goals := by
  apply Row314CompletionExponentCriterion.goals_iff_no_exponent.mpr
  rintro ⟨E,model⟩
  obtain ⟨n,j,p,m,positive,id,rep,price⟩ := supply E model
  have bin : n*(E/2^258)+1=2^(2*j) := by
    simpa only [pow_mul, show (2:ℕ)^2=4 by decide] using id
  have lower := cost model positive bin p m rep
  omega

#print axioms cost
#print axioms goals_of_budget
end CollatzConjecture.Row314Ray29SignedPowers

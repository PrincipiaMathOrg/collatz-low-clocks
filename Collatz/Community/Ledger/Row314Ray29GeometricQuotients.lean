import Collatz.Community.Ledger.Row314Ray29MultiplierScreen

namespace CollatzConjecture.Row314Ray29GeometricQuotients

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

private theorem drop_mod {M x a b : ℕ} (zero : a%M=0) : (x+a*b)%M=x%M := by
  rw [Nat.add_mod, Nat.mul_mod, zero]
  simp

/-- Unsigned portion of a signed binary expression; repetitions are allowed. -/
private def total (xs : List ℕ) : ℕ := (xs.map fun u => 2^u).sum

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
    (empty : ∀ u ∈ xs, u/128 ≠ i) :
    remainder (2^(128*(i+1))) xs ≤ xs.length * 2^(128*i) := by
  induction xs with
  | nil => simp [remainder]
  | cons u xs ih =>
    have ne := empty u (by simp)
    have tail := ih (fun v hv => empty v (by simp [hv]))
    have term : (2^u) % 2^(128*(i+1)) ≤ 2^(128*i) := by
      by_cases small : u ≤ 128*i
      · exact (Nat.mod_le _ _).trans (Nat.pow_le_pow_right (by decide) small)
      · have high : 128*(i+1) ≤ u := by omega
        simp [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 high)]
    change (2^u)%2^(128*(i+1)) + remainder (2^(128*(i+1))) xs ≤ (xs.length+1)*2^(128*i)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private def fits (i : ℕ) : Prop :=
  39 * 2^(128*i) < observed % 2^(128*(i+1)) ∧
  observed % 2^(128*(i+1)) + 39*2^(128*i) < 2^(128*(i+1))

private instance (i : ℕ) : Decidable (fits i) := inferInstanceAs (Decidable (_ ∧ _))

private def bands : Finset ℕ := (Finset.range 77).filter fits

private theorem many : 40 ≤ bands.card := by decide +kernel

private theorem band_cost (plus minus : List ℕ)
    (rep : (observed+total minus)%2^9856=total plus%2^9856) :
    40≤plus.length+minus.length := by
  by_contra! small
  let digits := ((plus++minus).map (fun u => u/128)).toFinset
  have used : bands ⊆ digits := by
    intro i hi
    obtain ⟨lim,lo,upper⟩ := Finset.mem_filter.mp hi
    have idx : i < 77 := Finset.mem_range.mp lim
    let M := 2^(128*(i+1))
    let C := 39*2^(128*i)
    have dv : M ∣ 2^9856 := Nat.pow_dvd_pow 2 (by omega)
    have calcmod := congrArg (fun x : ℕ => x % M) rep
    simp only [Nat.mod_mod_of_dvd _ dv] at calcmod
    by_contra absent
    have noexp (u : ℕ) (hu : u ∈ plus ++ minus) : u/128 ≠ i := by
      intro eq
      apply absent
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,eq⟩)
    have bp : remainder M plus ≤ C :=
      (gap_bound plus i (fun u h => noexp u (List.mem_append_left _ h))).trans
        (Nat.mul_le_mul_right _ (by omega))
    have bm : remainder M minus ≤ C :=
      (gap_bound minus i (fun u h => noexp u (List.mem_append_right _ h))).trans
        (Nat.mul_le_mul_right _ (by omega))
    change C < observed % M at lo
    change observed % M + C < M at upper
    change (observed+total minus)%M=total plus%M at calcmod
    rw [Nat.add_mod, total_mod minus, total_mod plus,
      Nat.mod_eq_of_lt (show remainder M minus < M by omega),
      Nat.mod_eq_of_lt (show remainder M plus < M by omega),
      Nat.mod_eq_of_lt (show observed%M+remainder M minus < M by omega)] at calcmod
    omega
  have hc := Finset.card_le_card used
  have hd : digits.card ≤ plus.length + minus.length := by
    simpa [digits] using List.toFinset_card_le ((plus++minus).map (fun u => u/128))
  exact (Nat.not_lt_of_ge (many.trans (hc.trans hd))) small

/-- A positive numerator or denominator differing by one from a binary power. -/
def NearPower (x : ℕ) : Prop := ∃ s : ℕ, x+1=2^s ∨ x=2^s+1

private theorem high {n s : ℕ} (large : 2^9906 ≤ n) (close : n ≤ 2^s+1) :
    9856 ≤ s := by
  by_contra! low
  have bnd := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 9855 by omega)
  have sep : (2:ℕ)^9855+1 < 2^9906 := by decide +kernel
  omega

/-- Any positive D whose multiple nD is one from a power of two needs at
least 40 signed powers to represent D. No summand-position bound is used. -/
theorem denominator_cost {E n k D : ℕ} (model : Model ray29 E) (hn : 0<n)
    (power : n*(E/2^258)+1=2^k) (hd : 0<D) (near : NearPower (n*D))
    (p m : List ℕ) (rep : D+(m.map (fun u : ℕ => 2^u)).sum=(p.map (fun u : ℕ => 2^u)).sum) :
    40 ≤ p.length+m.length := by
  change D+total m=total p at rep
  let A := E/2^258
  let M : ℕ := 2^9856
  have px := prefix_eq model
  have cmp : 0 < observed := by decide +kernel
  have posA : 0<A := by
    dsimp [A]
    have bound := Nat.mod_le (E/2^258) (2^9907)
    omega
  have big := Row314Ray29MultiplierScreen.lower model hn power
  have largeA : 2^9906 ≤ n*A :=
    big.trans (by simpa using Nat.mul_le_mul_left n (show 1≤A by omega))
  have largeD : 2^9906 ≤ n*D :=
    big.trans (by simpa using Nat.mul_le_mul_left n (show 1≤D by omega))
  change n*A+1=2^k at power
  have a0 : (n*A+1)%M=0 := by
    rw [power]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (high largeA (by omega)))
  have ap : A%M=observed%M := by
    have dv : M ∣ 2^9907 := Nat.pow_dvd_pow 2 (by decide)
    simpa only [Nat.mod_mod_of_dvd _ dv] using congrArg (fun x : ℕ => x % M) px
  obtain ⟨s,minus|plus⟩ := near
  · have d0 : (n*D+1)%M=0 := by
      rw [minus]
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (high largeD (by omega)))
    have poly : D+(n*D+1)*A=A+(n*A+1)*D := by ring
    have adr := congrArg (fun x : ℕ => x%M) poly
    change (D+(n*D+1)*A)%M=(A+(n*A+1)*D)%M at adr
    rw [drop_mod d0,drop_mod a0,ap] at adr
    apply band_cost p m
    change (observed+total m)%M=total p%M
    rw [← rep,Nat.add_mod observed,Nat.add_mod D,adr]
  · have s0 : (2^s)%M=0 := Nat.mod_eq_zero_of_dvd
      (Nat.pow_dvd_pow 2 (high largeD (by omega)))
    have poly : (A+D)+2^s*A=(n*A+1)*D := by
      calc
        _ = (2^s+1)*A+D := by ring
        _ = (n*A+1)*D := by rw [←plus]; ring
    have adr := congrArg (fun x : ℕ => x%M) poly
    change ((A+D)+2^s*A)%M=((n*A+1)*D)%M at adr
    rw [drop_mod s0,Nat.mul_mod,a0] at adr
    have ad : (A+D)%M=0 := by simpa using adr
    have swap := band_cost m p
    have eq : (observed+total p)%M=total m%M := by
      calc
        (observed+total p)%M = (A+total p)%M := by
          rw [Nat.add_mod observed,Nat.add_mod A,ap]
        _ = ((A+D)+total m)%M := by rw [←rep,Nat.add_assoc]
        _ = total m%M := by rw [Nat.add_mod,ad]; simp
    simpa only [Nat.add_comm m.length p.length] using swap eq

/-- In particular n cannot turn one number that is one from a binary power
into another. This includes all geometric sums with base a power of two. -/
theorem no_near_pair {E n k D : ℕ} (model : Model ray29 E) (hn : 0<n)
    (power : n*(E/2^258)+1=2^k) (hd : 0<D) (den : NearPower D) :
    ¬ NearPower (n*D) := by
  intro near
  obtain ⟨v,low|highv⟩ := den
  · have c := denominator_cost model hn power hd near [v] [0] (by simpa using low)
    simp at c
  · have c := denominator_cost model hn power hd near [v,0] [] (by simpa using highv)
    simp at c

private theorem geometric_dvd (b : ℕ) (hb : 0<b) (u : ℕ) : b-1 ∣ b^u-1 := by
  induction u with
  | zero => simp
  | succ u ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨d*b+1,?_⟩
    have pos : 0<b^u := Nat.pow_pos hb
    have eq : b^u=(b-1)*d+1 := by omega
    have last : b-1+1=b := by omega
    have step : b^(u+1)=(b-1)*(d*b+1)+1 := by
      rw [pow_succ,eq,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,
        Nat.add_assoc,last,Nat.mul_assoc]
    omega

/-- A genuine positive binary-power multiplier is never a geometric quotient
in an arbitrary positive power of two, under ordinary natural division. -/
theorem no_geometric {E n k : ℕ} (model : Model ray29 E) (hn : 0<n)
    (power : n*(E/2^258)+1=2^k) (u v : ℕ) (hv : 0<v) :
    n ≠ (2^(u*v)-1)/(2^v-1) := by
  intro eq
  have size := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hv
  simp only [pow_zero] at size
  have dvd : 2^v-1 ∣ 2^(u*v)-1 := by
    simpa only [Nat.mul_comm u v,pow_mul] using geometric_dvd (2^v) (Nat.two_pow_pos _) u
  have product : n*(2^v-1)+1=2^(u*v) := by
    rw [eq,Nat.div_mul_cancel dvd]
    exact Nat.sub_add_cancel (Nat.two_pow_pos _)
  exact no_near_pair model hn power (by omega : 0<2^v-1)
    ⟨v,Or.inl (by omega)⟩ ⟨u*v,Or.inl product⟩

/-- A positive quotient with a signed denominator budget of 39 and a
near-power numerator at each genuine finite history suffices for both goals. -/
theorem goals_of_quotient (supply : ∀ E, Model ray29 E →
    ∃ (n j D : ℕ) (p m : List ℕ), 0<n ∧ n*(E/2^258)+1=4^j ∧ 0<D ∧
    NearPower (n*D) ∧ D+(m.map (fun u : ℕ => 2^u)).sum=(p.map (fun u : ℕ => 2^u)).sum ∧
    p.length+m.length≤39) : Goals := by
  apply Row314CompletionExponentCriterion.goals_iff_no_exponent.mpr
  rintro ⟨E,model⟩
  obtain ⟨n,j,D,p,m,hn,power,hd,near,rep,small⟩ := supply E model
  have bin : n*(E/2^258)+1=2^(2*j) := by
    simpa only [pow_mul, show (2:ℕ)^2=4 by decide] using power
  have lower := denominator_cost model hn bin hd near p m rep
  omega

#print axioms denominator_cost
#print axioms no_near_pair
#print axioms no_geometric
#print axioms goals_of_quotient
end CollatzConjecture.Row314Ray29GeometricQuotients

import Collatz.Community.Ledger.TriplingPhysicalUnboundedExcursion

/-! A finite dyadic count for the actual source/target slow set in the
all-clock inverse-payment density theorem. The bound is entirely in natural
numbers, with one factor 6000 for lifts of a parity residue. -/
namespace CollatzConjecture.TriplingPhysicalSlowInputCount
open Function TriplingPhysicalBitHorizonWords TriplingPhysicalBitHorizonCount
open TriplingPhysicalUnboundedExcursion

def trace : ℕ → ℕ → List Bool
  | 0,_ => []
  | t+1,x => (if Even x then false else true) :: trace t (shortcutStep x)

theorem trace_spec (t x : ℕ) :
    trace t x ∈ words t ∧ (trace t x).length=t ∧ Route (trace t x) x (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => exact ⟨by simp [trace,words],rfl,rfl⟩
  | succ t ih =>
    obtain ⟨mem,len,r⟩ := ih (shortcutStep x)
    by_cases even : Even x
    · unfold trace words
      rw [ite_eq_left even]
      refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩),by simp [len],?_⟩
      rw [iterate_succ_apply]
      refine ⟨shortcutStep x,?_,r⟩
      rw [shortcutStep,ite_eq_left even]
      have := Nat.even_iff.mp even
      omega
    · unfold trace words
      rw [ite_eq_right even]
      refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩),by simp [len],?_⟩
      rw [iterate_succ_apply]
      refine ⟨shortcutStep x,?_,r⟩
      rw [shortcutStep,ite_eq_right even]
      have := (Nat.even_iff.not).mp even
      omega

theorem trace_mod {t x y : ℕ} (eq : trace t x=trace t y) : x ≡ y [MOD 2^t] := by
  let w:=trace t x
  obtain ⟨_,len,rx⟩ := trace_spec t x
  obtain ⟨_,_,ry⟩ := trace_spec t y
  rw [←eq] at ry
  have zero (z u : ℕ) (r : Route w z u) : 3^(odds w)*z+offset w ≡ 0 [MOD 2^t] := by
    rw [←(route_iff ..).mp r]
    change (2^(trace t x).length*u)%(2^t)=0%(2^t)
    simp [len]
  have mult := Nat.ModEq.add_right_cancel' (offset w) ((zero x _ rx).trans (zero y _ ry).symm)
  exact Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Coprime 2 3).pow_left t).pow_right (odds w)) mult

def needed (t : ℕ) := (5*(t-30)+7)/8
def eligible (t : ℕ) := (words t).filter fun w => decide (needed t ≤ odds w)

private theorem weight_filter (ws : List (List Bool)) (r : ℕ) :
    2^r * (ws.filter (fun w => decide (r≤odds w))).length ≤ mass ws := by
  induction ws with
  | nil => simp [mass]
  | cons w more ih =>
    by_cases enough : r≤odds w
    · have le : 2^r ≤ 2^(odds w) := Nat.pow_le_pow_right (by decide) enough
      simp only [List.filter_cons,enough,decide_true,ite_true,List.length_cons,Nat.mul_add,Nat.mul_one,mass,List.map_cons,List.sum_cons]
      change _ ≤ _ + mass more
      omega
    · have drop : ((w::more).filter (fun v => decide (r≤odds v))) =
          more.filter (fun v => decide (r≤odds v)) := by simp [enough]
      rw [drop]
      change _ ≤ 2^(odds w)+mass more
      exact ih.trans (Nat.le_add_left ..)

theorem eligible_mass (t : ℕ) : 2^(needed t)*(eligible t).length ≤ 3^t :=
  (weight_filter (words t) (needed t)).trans_eq (mass_all t)

theorem slow_count {X t : ℕ} (xp : 0 < X) (lo : 2^t≤X) (hi : X<2^(t+1))
    (s : Finset ℕ) (slow : ∀ x∈s, Slow X t x) :
    2^(needed t)*s.card ≤ 6000*3^t := by
  let tag := fun x : ℕ => (trace t x,x/2^t)
  let target := (eligible t).toFinset ×ˢ Finset.range 6000
  have maps : Set.MapsTo tag s target := by
    intro x mem
    have sx := slow x mem
    obtain ⟨allowed,len,rt⟩ := trace_spec t x
    have oo := (itinerary rt).2
    rw [len] at oo
    have high := slow_fraction xp lo sx
    have enough : needed t ≤ odds (trace t x) := by unfold needed;omega
    have bound := sx.1
    have all : x < 6000*(2^t) := by rw [pow_succ] at hi;omega
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨allowed,decide_eq_true_eq.mpr enough⟩),Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr all)⟩
  have inj : (s : Set ℕ).InjOn tag := by
    intro x _ y _ same
    have eqTrace : trace t x=trace t y := congrArg Prod.fst same
    have eqQuot : x/2^t=y/2^t := congrArg Prod.snd same
    have eqRem : x%(2^t)=y%(2^t) := trace_mod eqTrace
    calc
      x = x%(2^t)+(2^t)*(x/(2^t)) := (Nat.mod_add_div x _).symm
      _ = y%(2^t)+(2^t)*(y/(2^t)) := by rw [eqRem,eqQuot]
      _ = y := Nat.mod_add_div y _
  have card := Finset.card_le_card_of_injOn tag maps inj
  change s.card ≤ ((eligible t).toFinset ×ˢ Finset.range 6000).card at card
  rw [Finset.card_product,Finset.card_range] at card
  have extended := card.trans (Nat.mul_le_mul_right 6000 (eligible t).toFinset_card_le)
  calc
    _ ≤ 2^(needed t)*((eligible t).length*6000) := Nat.mul_le_mul_left _ extended
    _ = 6000*(2^(needed t)*(eligible t).length) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (eligible_mass t)

#print axioms trace_mod
#print axioms eligible_mass
#print axioms slow_count
end CollatzConjecture.TriplingPhysicalSlowInputCount

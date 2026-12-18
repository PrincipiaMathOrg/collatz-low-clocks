import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

namespace ItineraryBijection

/-- Compressed (shortcut) Collatz map. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Parity itinerary of length `L`: parities of `x, T x, ..., T^(L-1) x`,
with `true` for odd. -/
def itinerary : (L : ℕ) → ℕ → (Fin L → Bool)
  | 0, _ => fun i => i.elim0
  | L + 1, x => Fin.cons (decide (x % 2 = 1)) (itinerary L (T x))

theorem T_even {a : ℕ} : T (2 * a) = a := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem T_odd {a : ℕ} : T (2 * a + 1) = 3 * a + 2 := by
  unfold T
  rw [if_neg (by omega)]
  omega

/-- The itinerary of length `L` determines `x` modulo `2 ^ L`. -/
theorem modEq_of_itinerary_eq : ∀ {L x y : ℕ},
    itinerary L x = itinerary L y → x ≡ y [MOD 2 ^ L]
  | 0, _, _, _ => Nat.modEq_one
  | L + 1, x, y, h => by
      have h0 : decide (x % 2 = 1) = decide (y % 2 = 1) := by
        have := congrFun h 0
        simpa [itinerary] using this
      have htail : itinerary L (T x) = itinerary L (T y) := by
        funext i
        have := congrFun h i.succ
        simpa [itinerary] using this
      have ih : T x ≡ T y [MOD 2 ^ L] := modEq_of_itinerary_eq htail
      have hpar : x % 2 = y % 2 := by
        have hx : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hy : y % 2 < 2 := Nat.mod_lt _ (by norm_num)
        by_cases hx1 : x % 2 = 1 <;> by_cases hy1 : y % 2 = 1 <;>
          simp [hx1, hy1] at h0 ⊢ <;> omega
      rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · -- x = a + a
        obtain ⟨b, hb⟩ : ∃ b, y = 2 * b := by
          refine ⟨y / 2, ?_⟩
          have : y % 2 = 0 := by rw [← hpar]; omega
          omega
        subst hb
        rw [show a + a = 2 * a by ring, T_even, T_even] at ih
        have h2 := ih.mul_left' 2
        simpa [pow_succ', two_mul] using h2
      · -- x = 2a + 1
        obtain ⟨b, hb⟩ : ∃ b, y = 2 * b + 1 := by
          refine ⟨y / 2, ?_⟩
          have : y % 2 = 1 := by rw [← hpar]; omega
          omega
        subst hb
        rw [T_odd, T_odd] at ih
        -- cancel 3 modulo 2^L (coprime), then lift
        have h3 : (3 * a : ZMod (2 ^ L)) = 3 * b := by
          have h' : (3 * a + 2 : ℕ) ≡ 3 * b + 2 [MOD 2 ^ L] := ih
          have hz : ((3 * a + 2 : ℕ) : ZMod (2 ^ L)) = ((3 * b + 2 : ℕ) : ZMod (2 ^ L)) :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr h'
          push_cast at hz
          exact add_right_cancel hz
        have hunit : IsUnit (3 : ZMod (2 ^ L)) := by
          have h3u : IsUnit ((3 : ℕ) : ZMod (2 ^ L)) :=
            (ZMod.isUnit_iff_coprime 3 (2 ^ L)).mpr
              (Nat.Coprime.pow_right L (by decide))
          exact_mod_cast h3u
        have hab : (a : ZMod (2 ^ L)) = b := hunit.mul_left_cancel h3
        have hab' : a ≡ b [MOD 2 ^ L] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hab
        have := Nat.ModEq.mul_left' 2 hab'
        have hpow : 2 * 2 ^ L = 2 ^ (L + 1) := by rw [pow_succ']
        rw [hpow] at this
        exact this.add_right 1

/-- Conversely, congruent starts have the same itinerary. -/
theorem itinerary_eq_of_modEq : ∀ {L x y : ℕ},
    x ≡ y [MOD 2 ^ L] → itinerary L x = itinerary L y
  | 0, _, _, _ => funext fun i => i.elim0
  | L + 1, x, y, h => by
      have h2 : x ≡ y [MOD 2] :=
        h.of_dvd ⟨2 ^ L, by rw [pow_succ']⟩
      have hpar : x % 2 = y % 2 := h2
      have hT : T x ≡ T y [MOD 2 ^ L] := by
        rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · obtain ⟨b, hb⟩ : ∃ b, y = 2 * b := ⟨y / 2, by omega⟩
          subst hb
          rw [show a + a = 2 * a by ring, T_even, T_even]
          exact Nat.ModEq.mul_left_cancel' (c := 2) (a := a) (b := b) (m := 2 ^ L) (by norm_num) (by simpa [pow_succ', two_mul] using h)
        · obtain ⟨b, hb⟩ : ∃ b, y = 2 * b + 1 := ⟨y / 2, by omega⟩
          subst hb
          rw [T_odd, T_odd]
          have h' : 2 * a + 1 ≡ 2 * b + 1 [MOD 2 ^ (L + 1)] := h
          have hab : a ≡ b [MOD 2 ^ L] := by
            have := Nat.ModEq.mul_left_cancel' (c := 2) (a := a) (b := b) (m := 2 ^ L) (by norm_num) ?_
            · exact this
            · have h2a : 2 * a ≡ 2 * b [MOD 2 ^ (L + 1)] :=
                Nat.ModEq.add_right_cancel' 1 h'
              simpa [pow_succ'] using h2a
          exact (hab.mul_left 3).add_right 2
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [itinerary, hpar]
      · intro j
        simp [itinerary, itinerary_eq_of_modEq hT]

/-- `Φ_L` on residues `Fin (2^L)`. -/
def phi (L : ℕ) : Fin (2 ^ L) → (Fin L → Bool) :=
  fun x => itinerary L x

theorem phi_injective (L : ℕ) : Function.Injective (phi L) := by
  intro x y h
  have hmod : (x : ℕ) ≡ y [MOD 2 ^ L] := modEq_of_itinerary_eq h
  have hx : (x : ℕ) % 2 ^ L = x := Nat.mod_eq_of_lt x.isLt
  have hy : (y : ℕ) % 2 ^ L = y := Nat.mod_eq_of_lt y.isLt
  exact Fin.ext (by rw [← hx, ← hy]; exact hmod)

/-- The itinerary map `Φ_L : Z/2^L → {0,1}^L` is a bijection. -/
theorem phi_bijective (L : ℕ) : Function.Bijective (phi L) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨phi_injective L, ?_⟩
  simp

/-- Number of odd entries in an itinerary word. -/
def oddCount {L : ℕ} (w : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun i => w i = true).card

/-- Words of length `L` with exactly `o` odd entries: `Nat.choose L o` of them. -/
theorem card_words_oddCount (L o : ℕ) :
    Nat.card { w : Fin L → Bool // oddCount w = o } = Nat.choose L o := by
  have e : { w : Fin L → Bool // oddCount w = o } ≃
      { s : Finset (Fin L) // s.card = o } :=
    { toFun := fun w => ⟨Finset.univ.filter fun i => w.1 i = true, w.2⟩
      invFun := fun s => ⟨fun i => decide (i ∈ s.1), by
        have hfil : (Finset.univ.filter fun i => decide (i ∈ s.1) = true) = s.1 := by
          ext i
          simp
        unfold oddCount
        rw [hfil]
        exact s.2⟩
      left_inv := by
        intro w
        apply Subtype.ext
        funext i
        by_cases hi : w.1 i = true <;> simp [hi]
      right_inv := by
        intro s
        apply Subtype.ext
        ext i
        simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

/-- Exact binomial distribution: exactly `Nat.choose L o` residues mod `2^L`
have itinerary with `o` odd steps. In particular for `L = 4k` this is
`Bin(4k, 1/2)` over the full period of lifts. -/
theorem card_residues_oddCount (L o : ℕ) :
    Nat.card { x : Fin (2 ^ L) // oddCount (phi L x) = o } =
      Nat.choose L o := by
  have e : { x : Fin (2 ^ L) // oddCount (phi L x) = o } ≃
      { w : Fin L → Bool // oddCount w = o } :=
    Equiv.subtypeEquiv (Equiv.ofBijective (phi L) (phi_bijective L)) (fun _ => Iff.rfl)
  rw [Nat.card_congr e, card_words_oddCount]

#print axioms phi_bijective
#print axioms card_residues_oddCount

end ItineraryBijection

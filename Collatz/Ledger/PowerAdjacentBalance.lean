import Collatz.Ledger.PowerAdjacentTop

/-!
# Interaction between the old trit cuts and the three adjacent sets

The two odd trit gaps remain first after shrinking the pool.
In particular divisibility of the common minimum by 27 determines
both original positions and forces a different forward cut.
-/
namespace CollatzConjecture.PowerAdjacentRoom
open PowerAdjacentRules (Slot core)
open PowerTwinPrice (Legs Label)
open PowerSixBand (First)
open PowerTriplingBand (at_first)
open PowerCofactorPaths (Door)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 4300000
set_option maxRecDepth 65000

variable {d b a y x z m n : ℕ} {P : ℕ → Prop} {t : Slot → ℕ}

theorem trits (l : Legs d b a y x z) (p : Strict d b x z t P) (e : P a) (n : ¬P y) :
    PowerTritFirst.Gap P x ∧ PowerReverseFirst.Gap P z :=
  ⟨⟨l.up_odd,l.up_in.sound p.1 e,fun h => n (l.up_out.sound p.1 h)⟩,
   ⟨l.down_odd,l.down_in.sound p.1 e,fun h => n (l.down_out.sound p.1 h)⟩⟩

theorem divisible (g : PowerTritFirst.Gap P x) (k : PowerReverseFirst.Gap P z)
    (p : Strict d b x z t P) (f : First P m) :
    m ≤ 27*x ∧ m ≤ 9*z ∧ (27 ∣ m → m=27*x) ∧ (9 ∣ m → m=9*z) := by
  have o:=g.1
  have u:=k.1
  have i:=p.1.inv
  have s:=at_first i f
  have r:=s.bits
  have hi:=f.high
  have a₀ : m ≤ 27*x := le_of_not_gt fun w => g.2.2 (f.earlier _ (by omega) w)
  have b₀ : m ≤ 9*z := le_of_not_gt fun w => k.2.2 (f.earlier _ (by omega) w)
  refine ⟨a₀,b₀,?_,?_⟩
  · rintro ⟨w,h⟩
    by_contra q
    apply f.missing
    rw [h]
    exact p.1.up w (by omega) (by omega) (f.earlier _ (by omega) (by omega))
  rintro ⟨w,h⟩
  by_contra q
  apply f.missing
  rw [h]
  exact p.1.down w (by omega) (by omega) (by rw [show 27*w=3*m by omega];exact s.paid)

structure Balance (d b a x z m : ℕ) (t : Slot → ℕ) : Prop where
  up : Ticket d b m (idx t true)
  down : Ticket d b m (idx t false)
  order_up : x ≤ idx t true
  order_down : z ≤ idx t false
  exact_up : x=idx t true ↔ x%4=3
  exact_down : z=idx t false ↔ z%4=3
  different : idx t true ≠ idx t false
  early : 9*min x z ≤ 40*m
  min_up : m ≤ 27*x
  min_down : m ≤ 9*z
  large : 27 ∣ m → m=27*x ∧ z=3*x ∧ x < idx t true ∧ z=idx t false
  middle : 9 ∣ m → m=9*z ∧ z=idx t false
  between : ∀ n, First (Label d b a x z) n → n ≤ m

theorem balance (l : Legs d b a y x z) (g : Door d) (s : Six d b a y x z t)
    (p : Strict d b x z t P) (e : P a) (n : ¬P y) (f : First P m) (no : ¬Q P d) :
    Balance d b a x z m t := by
  have h:=s.positions p e n f
  obtain ⟨u,v⟩:=trits l p e n
  have i:=s.tickets g h p e n f no true
  have j:=s.tickets g h p e n f no false
  have b₀ : P (9*idx t true) ∧ ¬P (27*idx t true) := s.top_gap h p e n true
  have c₀ : P (27*idx t false) ∧ ¬P (9*idx t false) := s.top_gap h p e n false
  have o:=i.residue
  have r:=j.residue
  have a₁ : x ≤ idx t true := le_of_not_gt (fun w => b₀.2 (p.1.up _ (by omega) (by omega) b₀.1))
  have a₂ : z ≤ idx t false := le_of_not_gt (fun w => c₀.2 (p.1.down _ (by omega) (by omega) c₀.1))
  have h₁ : x=idx t true ↔ x%4=3 :=
    ⟨fun k => by omega,fun k => le_antisymm a₁ (earliest p h k (u:=true) u.2)⟩
  have h₂ : z=idx t false ↔ z%4=3 :=
    ⟨fun k => by omega,fun k => le_antisymm a₂ (earliest p h k (u:=false) v.2)⟩
  have q : PowerSquareFirst.Prior P (min x z) := fun _ w odd =>
    ⟨p.1.up _ odd (by omega),p.1.down _ odd (by omega)⟩
  have bits:=h.shape.bits
  obtain ⟨a₀,v₀,k₀,l₀⟩:=divisible u v p f
  refine ⟨i,j,a₁,a₂,h₁,h₂,?_,PowerSquareFirst.bound p.1.inv f q,a₀,v₀,?_,?_,?_⟩
  · intro eq
    exact c₀.2 (by rw [←eq];exact b₀.1)
  · intro q₀
    have k:=k₀ q₀
    have l:=l₀ (by omega)
    exact ⟨k,by omega,by omega,h₂.mpr (by omega)⟩
  · intro q₀
    have l:=l₀ q₀
    exact ⟨l,h₂.mpr (by omega)⟩
  intro w h₀
  exact le_of_not_gt fun a => f.missing ((h₀.earlier _ (by have := h.high;omega) a).sound p.1 e)

#print axioms trits
#print axioms divisible
#print axioms balance
end CollatzConjecture.PowerAdjacentRoom

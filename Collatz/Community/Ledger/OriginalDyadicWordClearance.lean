import Collatz.Community.Ledger.OriginalPositiveCenterClocks
import Collatz.Community.Ledger.WidePaidShortPaths

/-! # Positive integral sources at a dyadic reference endpoint

Working backward from N/2^q, the last even letter keeps the numerator.
The last odd letter replaces it by (N−2^(q−1))/3 whenever that is an
integer. A finite tree can exclude every nonpositive integral starting
value simultaneously. This gives a positive ordinary reference orbit
for the full portion preceding the last q letters.
-/
namespace CollatzConjecture.OriginalDyadicWordClearance

open Function
open TriplingPhysicalBitHorizonWords (Route odds offset odds_le route_iff itinerary)
open private actual_word from Collatz.Community.Ledger.OriginalPositiveCenterClocks
open private odds_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def PositiveTail (q N : ℕ) : Prop := ∀ v : List Bool, v.length=q → ∀ s : ℕ, offset v≠N+3^(odds v)*s

private def clearTail : ℕ → ℕ → Bool
  | 0,n => decide (0<n)
  | k+1,n => if 3^(k+1)<n+2^(k+1) then true else
      clearTail k n && (if n%3=(2^k)%3 then decide (2^k≤n) && clearTail k ((n-2^k)/3) else true)

private theorem max_offset (v : List Bool) : offset v+2^v.length ≤ 3^v.length := by
  induction v with
  | nil => decide
  | cons b v ih =>
    have lim:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (odds_le v)
    cases b <;> simp only [offset,List.length_cons,pow_succ] <;> omega

private theorem last_letter (v : List Bool) :
    offset (v++[false])=offset v ∧ offset (v++[true])=3*offset v+2^v.length := by
  induction v with
  | nil => decide
  | cons b v ih =>
    cases b <;> constructor <;> simp [offset,odds_append,odds,pow_succ,ih.1,ih.2] <;> ring

theorem sound {q n : ℕ} (yes : clearTail q n=true) : PositiveTail q n := by
  intro v len
  subst q
  induction v using List.reverseRecOn generalizing n with
  | nil =>
    have pos : 0<n := of_decide_eq_true yes
    intro s;change 0≠n+1*s;omega
  | append_singleton v b ih =>
    intro s hit
    have count : (v++[b]).length=v.length+1 := by simp
    have lim:=max_offset (v++[b])
    rw [hit,count] at lim
    have small : ¬3^(v.length+1)<n+2^(v.length+1) := by omega
    rw [count,clearTail,ite_eq_right small,Bool.and_eq_true] at yes
    cases b with
    | false =>
      rw [(last_letter v).1,odds_append,show odds [false]=0 by rfl,Nat.add_zero] at hit
      exact ih yes.1 s hit
    | true =>
      rw [(last_letter v).2,odds_append,show odds [true]=1 by rfl,pow_succ',Nat.mul_assoc] at hit
      have phase : n%3=(2^v.length)%3 := by omega
      rw [ite_eq_left phase,Bool.and_eq_true,decide_eq_true_eq] at yes
      exact ih yes.2.2 s (by omega)

abbrev numerator : ℕ := 3^53-8417*2^51

theorem scale : 0<numerator ∧ numerator<(8*196609)*2^64 ∧ numerator+8417*2^51=3^53 := by decide +kernel

theorem positive64 : PositiveTail 64 numerator := sound (by decide +kernel)

/-- The dyadic tail is the only nonordinary part of the reference word.
The preceding positive orbit is genuine, with its exact number of odd
steps and its affine shift from the actual source. -/
theorem lift_with_degree {q N X H u s x : ℕ} (positive : PositiveTail q N) (room : q ≤ s)
    (target : 2^q*X=N+3^H*u) (hit : T^[s] x=X) (exactOdds : shortcutOddCount s x=H) :
    ∃ (v : List Bool) (w z : ℕ), v.length=q ∧ N=3^(odds v)*w+offset v ∧
      0<w ∧ 0<z ∧ T^[s-q] z=w ∧ shortcutOddCount (s-q) z=H-odds v ∧ x=z+2^(s-q)*u ∧ odds v ≤ H := by
  let l:=s-q
  let y:=T^[l] x
  let h:=shortcutOddCount l x
  have total : l+q=s := Nat.sub_add_cancel room
  have arrives : T^[q] y=X := by dsimp only [y];rw [←iterate_add_apply,Nat.add_comm q l,total,hit]
  obtain ⟨v,len,path⟩:=actual_word q y
  rw [arrives] at path
  have vb : shortcutOddCount q y=odds v := len ▸ (itinerary path).2
  have hb : h+odds v=H := by
    rw [←vb];change shortcutOddCount l x+shortcutOddCount q (T^[l] x)=H
    rw [←shortcutOddCount_add,total,exactOdds]
  let jump:=3^h*u
  have reach:=(route_iff v y X).mp path
  rw [len,target] at reach
  have source : N+3^(odds v)*jump=3^(odds v)*y+offset v := by
    rw [show 3^(odds v)*jump=3^H*u by dsimp only [jump];rw [←Nat.mul_assoc,←pow_add,Nat.add_comm,hb]]
    exact reach
  have large : jump<y := by
    by_contra! small
    apply positive v len (jump-y)
    rw [Nat.mul_sub]
    have side:=Nat.mul_le_mul_left (3^(odds v)) small
    omega
  let w:=y-jump
  have wp : 0<w := Nat.sub_pos_of_lt large
  have split : y=w+jump := (Nat.sub_add_cancel large.le).symm
  have form : N=3^(odds v)*w+offset v := by rw [split,Nat.mul_add] at source;omega
  obtain ⟨z,zp,atW,shift,zo,_⟩:=WidePaidShortPaths.lift_from_center wp (show shortcutOddCount l x=h from rfl)
    (show T^[l] x=w+3^h*u from split)
  exact ⟨v,w,z,len,form,wp,zp,atW,by rw [←hb,Nat.add_sub_cancel];exact zo,shift,by omega⟩

theorem lift {q N X H u s x : ℕ} (positive : PositiveTail q N) (room : q ≤ s)
    (target : 2^q*X=N+3^H*u) (hit : T^[s] x=X) (exactOdds : shortcutOddCount s x=H) :
    ∃ (v : List Bool) (w z : ℕ), v.length=q ∧ N=3^(odds v)*w+offset v ∧
      0<w ∧ 0<z ∧ T^[s-q] z=w ∧ shortcutOddCount (s-q) z=H-odds v ∧ x=z+2^(s-q)*u := by
  obtain ⟨v,w,z,len,ref,wp,zp,atW,odd,shift,_⟩:=lift_with_degree positive room target hit exactOdds
  exact ⟨v,w,z,len,ref,wp,zp,atW,odd,shift⟩

#print axioms positive64
#print axioms lift
end CollatzConjecture.OriginalDyadicWordClearance

import Collatz.Community.Ledger.BalancedMeetingShareCeiling
import Collatz.Community.Ledger.SparseRowZeroWordCodes

/-!
# The full-source share ceiling for arbitrary ordered blocks

A Boolean word records each expanding and returning block in its actual position.
Its affine intercept and ternary address may depend on the whole word. The count
takes the union over all finite words at the same physical cutoff.
-/
namespace CollatzConjecture.PermutedMeetingShareCeiling
open Function
open TriplingOneFamilySparseRequests (drops)
open TriplingMersenneSupport (S)
open BalancedMeetingAddressBounds (Receipt remClock)
open BalancedMeetingShareCeiling (upTo)
open SparseRowZeroReverseLift (Lift)
open SparseRowZeroWordCodes (seed)

def length (word : List Bool) := 15+22*word.count true+19*word.count false
def odds (word : List Bool) := 4+14*word.count true+8*word.count false
def p (word : List Bool) := length word+16

/-- The actual forward endpoint and inclusive source test on a fixed ordered
word with its own affine intercept and ternary address. -/
structure Occurrence (q a : List Bool → ℕ) (word : List Bool) (B X t : ℕ) : Prop where
  arith : Receipt (length word) (odds word) (q word) (a word) B X t
  endpoint : shortcutStep^[p word] X=t-1
  live : drops X (Nat.size X) X=false

def Full (q a : List Bool → ℕ) (B : ℕ) : Prop :=
  ∃ word X t, Occurrence q a word B X t ∧ p word ≤ Nat.size X

private theorem count_sum (w : List Bool) : w.count true+w.count false=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

/-- Lower balance forces enough expanding blocks to encode the complete
ordered word and the fixed 64-bit tag. -/
theorem expanding_dominates {u v : ℕ}
    (lower : 64*2^(15+22*u+19*v) ≤ 3^(4+14*u+8*v)) : 59+25*v ≤ u := by
  have ua := Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^56 ≤ 2^89) u
  have va := Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^32 ≤ 2^51) v
  have exp : 2^(84+88*u+76*v) < 2^(26+89*u+51*v) := calc
    2^(84+88*u+76*v) = (64*2^(15+22*u+19*v))^4 := by
      rw [show 84+88*u+76*v=(6+(15+22*u+19*v))*4 by ring,pow_mul,pow_add]
      rfl
    _ ≤ (3^(4+14*u+8*v))^4 := Nat.pow_le_pow_left lower 4
    _ = 3^(16+56*u+32*v) := by rw [←pow_mul];congr 1;ring
    _ < 2^(26+89*u+51*v) := by
      simp only [pow_add,pow_mul]
      apply Nat.mul_lt_mul_of_lt_of_le _ va (by positivity)
      exact Nat.mul_lt_mul_of_lt_of_le (by decide +kernel) ua (by positivity)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp exp
  omega

theorem coding_room {q a : List Bool → ℕ} {w : List Bool} {B X t : ℕ}
    (occ : Occurrence q a w B X t) : 320+8*w.length ≤ p w := by
  have := expanding_dominates occ.arith.lower_balance
  have := count_sum w
  dsimp [p,length]
  omega

private theorem copy {q a : List Bool → ℕ} {w : List Bool} {B X t : ℕ}
    (occ : Occurrence q a w B X t) (size : p w ≤ Nat.size X) (tag : Fin (2^64)) :
    ∃ z : ℕ, Lift (p w) (remClock (length w) X) (seed (p w) w tag) (t-1) X z := by
  have room := coding_room occ
  obtain ⟨_,row,pre,gain⟩ := SparseRowZeroWordCodes.seed_spec room tag
  have lim := (BalancedMeetingAddressBounds.full_source_bounds occ.arith size).2.1
  have clk : Nat.size X=p w+remClock (length w) X := by unfold remClock p at *;omega
  exact SparseRowZeroReverseLift.reverse_lift (by omega) row pre gain clk occ.endpoint (by omega) occ.live

private theorem collapse {q a : List Bool → ℕ} {w w' : List Bool} {B D X Z t s z z' : ℕ}
    {tag tag' : Fin (2^64)} (leftOcc : Occurrence q a w B X t) (rightOcc : Occurrence q a w' D Z s)
    (left : Lift (p w) (remClock (length w) X) (seed (p w) w tag) (t-1) X z)
    (right : Lift (p w') (remClock (length w') Z) (seed (p w') w' tag') (s-1) Z z')
    (same : (z+1)/4=(z'+1)/4) : B=D ∧ tag=tag' := by
  have la := left.parent_eq
  have lb := right.parent_eq
  have zz : z=z' := by omega
  subst z'
  obtain ⟨rfl,tagEq⟩ := SparseRowZeroWordCodes.separate (coding_room leftOcc) (coding_room rightOcc)
    left.seed right.seed
  have ha := left.shell
  have hb := right.shell
  have clocks : remClock (length w) X=remClock (length w) Z := by omega
  have suffix := right.tail
  rw [←clocks] at suffix
  have recovered := BalancedMeetingAddressBounds.unique leftOcc.arith rightOcc.arith clocks
    (left.tail.symm.trans suffix)
  exact ⟨recovered.2,tagEq⟩

/-- At every cutoff the union of all full-sized ordered-word occurrences
has relative share at most 2⁻⁶⁴ among the original positive sparse parents. -/
theorem full_count (q a : List Bool → ℕ) (Y : ℕ) :
    2^64*(upTo (Full q a) Y).card ≤ (upTo S Y).card := by
  classical
  have witnesses (B : ℕ) : Full q a B → ∃ w X t, Occurrence q a w B X t ∧ p w ≤ Nat.size X := id
  choose! w X t occurs sized using witnesses
  have copies (B : ℕ) (tag : Fin (2^64)) (yes : Full q a B) :=
    copy (occurs B yes) (sized B yes) tag
  choose! z good using copies
  let phys (b : ℕ × Fin (2^64)) := (z b.1 b.2+1)/4
  have count : ((upTo (Full q a) Y) ×ˢ (Finset.univ : Finset (Fin (2^64)))).card ≤ (upTo S Y).card := by
    apply Finset.card_le_card_of_injOn phys
    · rintro ⟨B,tag⟩ mem
      obtain ⟨rng,yes⟩ := Finset.mem_filter.mp (Finset.mem_product.mp mem).1
      have lim := (Finset.mem_Icc.mp rng).2
      have c := good B tag yes
      have first := c.parent_eq
      have last := c.parent_le
      have back := (BalancedMeetingAddressBounds.full_source_bounds (occurs B yes).arith (sized B yes)).2.2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨by dsimp [phys];omega,by dsimp [phys];omega⟩,c.sparse⟩
    · rintro ⟨B,tag⟩ mem ⟨D,tag'⟩ mem' same
      have first := (Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2
      have last := (Finset.mem_filter.mp (Finset.mem_product.mp mem').1).2
      obtain ⟨rfl,rfl⟩ := collapse (occurs B first) (occurs D last) (good B tag first) (good D tag' last) same
      rfl
  simpa only [Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.mul_comm] using count

#print axioms expanding_dominates
#print axioms full_count
end CollatzConjecture.PermutedMeetingShareCeiling

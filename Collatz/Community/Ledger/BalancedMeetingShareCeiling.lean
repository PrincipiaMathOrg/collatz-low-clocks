import Collatz.Community.Ledger.BalancedMeetingAddressBounds
import Collatz.Community.Ledger.SparseRowZeroReverseLift
import Collatz.Community.Ledger.SparseRowZeroPrefixCodes
import Collatz.Community.Ledger.SparseOriginalCountGrowth

/-!
# A uniform upper count on the full surviving balanced-word construction

At the same physical cutoff, each full-sized source admits 2^64 distinct
partners in the original sparse set. The prefix identifies its word index
and tag, the source size identifies its remaining horizon, and its
binary terminal together with the ternary address identifies its parent.
This counts the union of all word indices, including every surviving
terminal suffix. Short sources add at most log2(Y)+25 parents.
-/
namespace CollatzConjecture.BalancedMeetingShareCeiling

open Function
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (drops)
open BalancedMeetingAddressBounds (Receipt remClock)
open SparseRowZeroReverseLift (Lift)
open SparseRowZeroPrefixCodes (seed)

structure Words where
  repetitions : ℕ → ℕ
  intercept : ℕ → ℕ
  address : ℕ → ℕ

def length (f : Words) (v : ℕ) := 15+22*f.repetitions v+19*v
def odds (f : Words) (v : ℕ) := 4+14*f.repetitions v+8*v
def p (f : Words) (v : ℕ) := length f v+16

/-- Arithmetic of the starter, the expanding blocks, and the terminal
on the given original occurrence. There is no restriction on the tail
apart from its actual original inclusive no-drop test. -/
structure Occurrence (f : Words) (v B X t : ℕ) : Prop where
  arith : Receipt (length f v) (odds f v) (f.intercept v) (f.address v) B X t
  starter : 32768*shortcutStep^[15] B=81*B+5462
  blocks : ∀ k < f.repetitions v,
    4194304*shortcutStep^[22*(k+1)+15] B=4782969*shortcutStep^[22*k+15] B+4947833
  endpoint : shortcutStep^[p f v] X=t-1
  live : drops X (Nat.size X) X=false

def Any (f : Words) (B : ℕ) := ∃ v X t, Occurrence f v B X t
def Full (f : Words) (B : ℕ) := ∃ v X t, Occurrence f v B X t ∧ p f v ≤ Nat.size X
def Short (f : Words) (B : ℕ) := ∃ v X t, Occurrence f v B X t ∧ Nat.size X < p f v

noncomputable def upTo (P : ℕ → Prop) (Y : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 1 Y).filter P

private theorem repetition_room {f : Words} {v B X t : ℕ} (h : Occurrence f v B X t) :
    15+v ≤ f.repetitions v := by
  let u:=f.repetitions v
  have a := Nat.pow_le_pow_left (by decide : (3:ℕ)^14 ≤ 2^23) u
  have b := Nat.pow_le_pow_left (by decide : (3:ℕ)^8 ≤ 2^18) v
  have lim : 3^(odds f v) < 2^(7+23*u+18*v) := by
    rw [odds]
    change 3^(4+14*u+8*v) < _
    simp only [pow_add,pow_mul]
    apply Nat.mul_lt_mul_of_lt_of_le _ b (by positivity)
    exact Nat.mul_lt_mul_of_lt_of_le (by decide) a (by positivity)
  have lo := h.arith.lower_balance
  have eq : 64*2^(length f v)=2^(21+22*u+19*v) := by
    rw [show 21+22*u+19*v=6+(length f v) by dsimp [u,length];omega,pow_add]
    rfl
  rw [eq] at lo
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (lo.trans_lt lim)
  change 15+v ≤ u
  omega

private theorem room {f : Words} {v B X t : ℕ} (h : Occurrence f v B X t) :
    361+19*v ≤ p f v := by
  have := repetition_room h
  dsimp only [p,length]
  omega

private theorem expanding {u : ℕ} {z : ℕ → ℕ}
    (step : ∀ k < u, 4194304*z (k+1)=4782969*z k+4947833) :
    2^(22*u)*(588665*z u+4947833)=4782969^u*(588665*z 0+4947833) := by
  have all (k : ℕ) (ku : k ≤ u) :
      2^(22*k)*(588665*z k+4947833)=4782969^k*(588665*z 0+4947833) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have eq := step k (by omega)
      have smooth : 4194304*(588665*z (k+1)+4947833)=4782969*(588665*z k+4947833) := by omega
      have prev := ih (by omega)
      calc
        _ = 2^(22*k)*(4194304*(588665*z (k+1)+4947833)) := by
          rw [show 22*(k+1)=22*k+22 by omega,pow_add,show (2:ℕ)^22=4194304 by decide];ring
        _ = 4782969*(2^(22*k)*(588665*z k+4947833)) := by rw [smooth];ring
        _ = _ := by rw [prev,pow_succ];ring
  exact all u le_rfl

private theorem index_bound {f : Words} {v B X t : ℕ} (h : Occurrence f v B X t) :
    v ≤ B.log2+24 := by
  have rep := expanding (z:=fun k => shortcutStep^[22*k+15] B) h.blocks
  have lim := BalancedMeetingAddressBounds.repetition_limit h.arith.parent_pos h.starter rep
  have := repetition_room h
  omega

private theorem copy {f : Words} {v B X t : ℕ} (h : Occurrence f v B X t)
    (size : p f v ≤ Nat.size X) (tag : Fin (2^64)) :
    ∃ w : ℕ, Lift (p f v) (remClock (length f v) X) (seed (p f v) v tag) (t-1) X w := by
  have room' := room h
  obtain ⟨_,row,pre,gain⟩ := SparseRowZeroPrefixCodes.seed_spec room' tag
  have lim := (BalancedMeetingAddressBounds.full_source_bounds h.arith size).2.1
  have clk : Nat.size X=p f v+remClock (length f v) X := by
    unfold remClock p at *;omega
  exact SparseRowZeroReverseLift.reverse_lift (by omega) row pre gain clk h.endpoint (by omega) h.live

private theorem collapse {f : Words} {v v' B D X Z t s w w' : ℕ} {tag tag' : Fin (2^64)}
    (a : Occurrence f v B X t) (b : Occurrence f v' D Z s)
    (left : Lift (p f v) (remClock (length f v) X) (seed (p f v) v tag) (t-1) X w)
    (right : Lift (p f v') (remClock (length f v') Z) (seed (p f v') v' tag') (s-1) Z w')
    (same : (w+1)/4=(w'+1)/4) : B=D ∧ tag=tag' := by
  have sa := left.parent_eq
  have sb := right.parent_eq
  have ww : w=w' := by omega
  subst w'
  obtain ⟨rfl,tagEq⟩ := SparseRowZeroPrefixCodes.separate (room a) (room b) left.seed right.seed
  have ha := left.shell
  have hb := right.shell
  have clocks : remClock (length f v) X=remClock (length f v) Z := by omega
  have r := right.tail
  rw [←clocks] at r
  have addr := BalancedMeetingAddressBounds.unique a.arith b.arith clocks (left.tail.symm.trans r)
  exact ⟨addr.2,tagEq⟩

/-- The union over all word indices injects at least 2^64 original sparse
parents per full-sized input, all at or below the very same cutoff. -/
theorem full_count (f : Words) (Y : ℕ) :
    2^64*(upTo (Full f) Y).card ≤ (upTo S Y).card := by
  classical
  have witnesses (B : ℕ) : Full f B → ∃ v X t, Occurrence f v B X t ∧ p f v ≤ Nat.size X := id
  choose! v X t occurs sized using witnesses
  have copies (B : ℕ) (tag : Fin (2^64)) (yes : Full f B) :=
    copy (occurs B yes) (sized B yes) tag
  choose! w good using copies
  let phys (a : ℕ × Fin (2^64)) := (w a.1 a.2+1)/4
  have cnt : ((upTo (Full f) Y) ×ˢ (Finset.univ : Finset (Fin (2^64)))).card ≤ (upTo S Y).card := by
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
  simpa only [Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.mul_comm] using cnt

/-- For any fixed index there is at most one parent whose source horizon
ends before the head. The expanding block bounds how many indices occur. -/
theorem short_count (f : Words) (Y : ℕ) : (upTo (Short f) Y).card ≤ Y.log2+25 := by
  classical
  have witnesses (B : ℕ) : Short f B → ∃ v X t, Occurrence f v B X t ∧ Nat.size X < p f v := id
  choose! v X t occurs sized using witnesses
  have lim : (upTo (Short f) Y).card ≤ (Finset.range (Y.log2+25)).card := by
    apply Finset.card_le_card_of_injOn v
    · intro B mem
      obtain ⟨rng,yes⟩ := Finset.mem_filter.mp mem
      have bound := index_bound (occurs B yes)
      obtain ⟨bp,by'⟩ := Finset.mem_Icc.mp rng
      have ly : B.log2 ≤ Y.log2 := (Nat.le_log2 (by omega : Y≠0)).mpr
        (((Nat.le_log2 (by omega : B≠0)).mp (le_rfl : B.log2 ≤ B.log2)).trans by')
      exact Finset.mem_range.mpr (by omega)
    · intro B mem D mem' eq
      obtain ⟨_,yes⟩ := Finset.mem_filter.mp mem
      obtain ⟨_,yes'⟩ := Finset.mem_filter.mp mem'
      have b := (occurs B yes).arith
      have d := (occurs D yes').arith
      have small := sized B yes
      rw [eq] at b small
      have low := sized D yes'
      have a : remClock (length f (v D)) (X B)=0 := by unfold remClock;unfold p at small;omega
      have c : remClock (length f (v D)) (X D)=0 := by unfold remClock;unfold p at low;omega
      exact (BalancedMeetingAddressBounds.unique b d (a.trans c.symm)
        (by simp only [a,pow_zero,Nat.ModEq,Nat.mod_one])).2
  simpa only [Finset.card_range] using lim

/-- Every original survivor admitted by these word data is counted,
including the small source exceptions. -/
theorem all_count (f : Words) (Y : ℕ) :
    2^64*(upTo (Any f) Y).card ≤ (upTo S Y).card+2^64*(Y.log2+25) := by
  classical
  have sub : upTo (Any f) Y ⊆ upTo (Full f) Y ∪ upTo (Short f) Y := by
    intro B mem
    obtain ⟨rng,v,X,t,h⟩ := Finset.mem_filter.mp mem
    by_cases big : p f v ≤ Nat.size X
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨rng,v,X,t,h,big⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨rng,v,X,t,h,by omega⟩)
  have cnt := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have mult := Nat.mul_le_mul_left (2^64) cnt
  rw [Nat.mul_add] at mult
  exact mult.trans (Nat.add_le_add (full_count f Y) (Nat.mul_le_mul_left (2^64) (short_count f Y)))

/-- An integer form of the upper relative share 1/2^64. The threshold
is uniform in the choice of balanced word data. -/
theorem limiting_ceiling (K : ℕ) : ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ f : Words,
    K*2^64*(upTo (Any f) Y).card ≤ (K+1)*(upTo S Y).card := by
  obtain ⟨Y₀,high⟩ := SparseOriginalCountGrowth.dominates_log (K*2^64)
  refine ⟨Y₀,?_⟩
  intro Y large f
  have absorb : K*2^64*(Y.log2+25) ≤ (upTo S Y).card := high Y large
  have raw := Nat.mul_le_mul_left K (all_count f Y)
  calc
    _ = K*(2^64*(upTo (Any f) Y).card) := by rw [Nat.mul_assoc]
    _ ≤ _ := raw
    _ = K*(upTo S Y).card+(K*2^64)*(Y.log2+25) := by ring
    _ ≤ K*(upTo S Y).card+(upTo S Y).card := Nat.add_le_add_left absorb _
    _ = _ := by ring

/-- In particular all surviving tails together eventually account for
strictly less than one thousandth of the original sparse population. -/
theorem below_one_per_thousand : ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ f : Words,
    1000*(upTo (Any f) Y).card < (upTo S Y).card := by
  obtain ⟨a,cnt⟩ := limiting_ceiling 1
  obtain ⟨b,high⟩ := SparseOriginalCountGrowth.dominates_log 1
  refine ⟨max a b,?_⟩
  intro Y large f
  have comparison := cnt Y ((le_max_left a b).trans large) f
  have positive : 1*(Y.log2+25) ≤ (upTo S Y).card := high Y ((le_max_right a b).trans large)
  norm_num at comparison positive
  omega

#print axioms full_count
#print axioms short_count
#print axioms all_count
#print axioms limiting_ceiling
#print axioms below_one_per_thousand
end CollatzConjecture.BalancedMeetingShareCeiling

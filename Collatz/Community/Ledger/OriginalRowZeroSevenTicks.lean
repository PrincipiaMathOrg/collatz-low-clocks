import Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
import Collatz.Ledger.SignedShortcutClock

/-! # All smaller-source routes into the first seven wide-row advances

At tick seven, clearing the denominator of the positive rational center
gives 2677/64. Six inverse steps restore an integer center. Among the
values through 80, only 32 occurs, always with four odd inverse steps.
Every positive center seed through 22 stays within 80, and only 21
visits 32, at its first step.
-/
namespace CollatzConjecture.OriginalRowZeroSevenTicks
open Function
open TriplingPhysicalBitHorizonWords (Route odds offset itinerary route_iff)
open TriplingInverseWordFirstAddress (Address address_iff_source positive_source)
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
open private odds_append route_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
local notation "T" => shortcutStep

private def choices : ℕ → List (List Bool)
  | 0 => [[]]
  | k+1 => (choices k).map (false::·) ++ (choices k).map (true::·)

private theorem in_choices (w : List Bool) : w ∈ choices w.length := by
  induction w with
  | nil => simp [choices]
  | cons b w ih =>
    cases b <;> simp [choices,List.mem_append,ih]

private abbrev ShortTest (w : List Bool) :=
  2^w.length*2677 ≡ 64*offset w [MOD 3^odds w] →
    128*3^odds w ≤ 243*2^w.length ∧ 128*offset w ≤ 251*2^w.length

private theorem short_test {w : List Bool} (len : w.length < 6) : ShortTest w := by
  have all_ok : (((List.range 6).flatMap choices).all fun u => decide (ShortTest u)) = true := by
    decide +kernel
  have mem : w ∈ (List.range 6).flatMap choices := List.mem_flatMap.mpr
    ⟨w.length,List.mem_range.mpr len,in_choices w⟩
  exact of_decide_eq_true (List.all_eq_true.mp all_ok _ mem)

private abbrev SixTest (v : List Bool) :=
  offset v < 2677 ∧ ∀ z : Fin 81, 3^odds v*z.val+offset v=2677 → z.val=32 ∧ odds v=4

private theorem six_test {v : List Bool} (len : v.length=6) : SixTest v := by
  have all_ok : ((choices 6).all fun w => decide (SixTest w)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all_ok _ (len ▸ in_choices v))

private theorem small_orbits {s : ℕ} (small : s<23) (k : ℕ) :
    T^[k] s ≤ 80 ∧ (T^[k] s=32 → s=21 ∧ k=1) := by
  have early : ∀ a : Fin 23, ∀ i : Fin 16,
      T^[i.val] a.val ≤ 80 ∧ (T^[i.val] a.val=32 → a.val=21 ∧ i.val=1) := by decide +kernel
  by_cases initial : k<16
  · exact early ⟨s,small⟩ ⟨k,initial⟩
  have enter : ∀ a : Fin 23, T^[16] a.val<3 := by decide +kernel
  have stable {x : ℕ} (start : x<3) (j : ℕ) : T^[j] x<3 := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have next : ∀ a : Fin 3, T a.val<3 := by decide
      rw [iterate_succ_apply']
      exact next ⟨_,ih⟩
  have low := stable (enter ⟨s,small⟩) (k-16)
  rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : 16≤k)] at low
  change T^[k] s<3 at low
  omega

private theorem center {u : List Bool} {p Z z : ℕ} (pos : 0<z) (scope : z≤Z)
    (phase : Z ≡ z [MOD 3^odds u]) (cp : 0<p) (path : Route u p Z) :
    ∃ s>0, Route u s z ∧ Z*s≤z*p := by
  have source := (address_iff_source u (pos.trans_le scope)).mpr ⟨p,cp,path⟩
  have addr : Address u z := (phase.mul_left _).symm.trans source
  obtain ⟨s,sp,sh⟩ := positive_source u pos addr
  refine ⟨s,sp,sh,?_⟩
  have low := (route_iff ..).mp sh
  have high := (route_iff ..).mp path
  have bias := Nat.mul_le_mul_right (offset u) scope
  apply Nat.le_of_mul_le_mul_left (c:=3^odds u) _ (by positivity)
  nlinarith only [congrArg (Z*·) low,congrArg (z*·) high,bias]

private theorem short_source {n X p H : ℕ} {w : List Bool} (mass : 128*X=243*n+251)
    (near : 64*X ≡ 2677 [MOD 3^H]) (small : w.length<6) (budget : odds w≤H)
    (path : Route w p X) : n≤p := by
  have bal := (route_iff ..).mp path
  have eqn : 2^w.length*(64*X)=64*offset w+3^odds w*(64*p) := calc
    _ = 64*(2^w.length*X) := by ring
    _ = _ := by rw [bal]; ring
  have congr : 64*offset w ≡ 2^w.length*(64*X) [MOD 3^odds w] :=
    (Nat.modEq_iff_exists_eq_add (by omega)).mpr ⟨64*p,eqn⟩
  have ok := ((near.of_dvd (pow_dvd_pow 3 budget)).mul_left (2^w.length)).symm.trans congr.symm
  obtain ⟨rate,bias⟩ := short_test small ok
  have lower := Nat.add_le_add (Nat.mul_le_mul_right n rate) bias
  have physical : (243*2^w.length)*n+251*2^w.length =
      (128*3^odds w)*p+128*offset w := calc
    _ = 2^w.length*(243*n+251) := by ring
    _ = 128*(2^w.length*X) := by rw [←mass]; ring
    _ = _ := by rw [bal]; ring
  rw [physical] at lower
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right lower) (by positivity)

private theorem scale_bound {n X Z z D O : ℕ} (large : 23≤n)
    (mass : 128*X=243*n+251) (actual : 64*X=D*Z+O) (shadow : 2677=D*z+O)
    (pos : 0<D) : z*n≤23*Z := by
  apply Nat.le_of_mul_le_mul_left (c:=2*D) _ (by positivity)
  have offset_bound := Nat.mul_le_mul_right O large
  nlinarith only [congrArg (·*(2*n)) shadow,congrArg (·*46) actual,congrArg (·*23) mass,offset_bound]

/-- A dyadic center of 2677/64 prohibits every cheaper route of degree
at most H; its length may be arbitrarily large. -/
theorem seventh {n X p H : ℕ} {w : List Bool} (large : 23≤n) (mass : 128*X=243*n+251)
    (near : 64*X ≡ 2677 [MOD 3^H]) (cp : 0<p) (cheap : p<n) (path : Route w p X) :
    H<odds w := by
  by_contra! budget
  by_cases small : w.length<6
  · exact cheap.not_ge (short_source mass near small budget path)
  let u := w.take (w.length-6)
  let v := w.drop (w.length-6)
  have join : u++v=w := List.take_append_drop .. 
  have len : v.length=6 := by dsimp only [v]; rw [List.length_drop]; omega
  obtain ⟨Z,pre,last⟩ := (route_append u v p X).mp (join ▸ path)
  have count : odds u+odds v≤H := by rw [←odds_append,join]; exact budget
  have actual : 64*X=3^odds v*Z+offset v := by
    simpa only [len,show (2:ℕ)^6=64 by decide] using (route_iff ..).mp last
  have ph : offset v ≡ 64*X [MOD 3^odds v] :=
    (Nat.modEq_iff_exists_eq_add (by omega)).mpr ⟨Z,by omega⟩
  have together := ph.trans (near.of_dvd (pow_dvd_pow 3 (by omega : odds v≤H)))
  have table := six_test len
  obtain ⟨z,form⟩ := (Nat.modEq_iff_exists_eq_add table.1.le).mp together
  have atSmall : 2677=3^odds v*z+offset v := by omega
  have zp : 0<z := by
    by_contra! zero
    rw [show z=0 by omega,Nat.mul_zero,Nat.zero_add] at atSmall
    have := table.1
    omega
  have scope : z≤Z := Nat.le_of_mul_le_mul_left (c:=3^odds v) (by omega) (by positivity)
  have both := near.of_dvd (pow_dvd_pow 3 (by omega : odds v+odds u≤H))
  rw [actual,atSmall,pow_add] at both
  have same := Nat.ModEq.mul_left_cancel' (by positivity : 3^odds v≠0)
    (Nat.ModEq.add_right_cancel' (offset v) both)
  obtain ⟨s,_,sh,ratio⟩ := center zp scope same cp pre
  have cap := scale_bound large mass actual atSmall (by positivity)
  have strict := ratio.trans_lt ((Nat.mul_lt_mul_of_pos_left cheap zp).trans_le cap)
  rw [Nat.mul_comm 23 Z] at strict
  have low := small_orbits (Nat.lt_of_mul_lt_mul_left strict) u.length
  rw [(itinerary sh).1] at low
  obtain ⟨sz,degree⟩ := table.2 ⟨z,by omega⟩ atSmall.symm
  change z=32 at sz
  have clock := (low.2 sz).2
  rw [degree] at actual atSmall
  rw [sz] at atSmall
  norm_num at actual atSmall
  have relation : 2*Z=3*n+1 := by omega
  have physical := (itinerary pre).1
  rw [clock,iterate_one] at physical
  unfold shortcutStep at physical
  split at physical <;> omega

/-- Uniformly at each of clocks zero through seven, an incoming path
from any strictly smaller positive integer must exceed the odd budget. -/
theorem first_seven {k B H p i j : ℕ} (row : B=10+288*k)
    (phase : 6*B-1 ≡ 32 [MOD 3^(H+2)]) (cp : 0<p) (cheap : p<4*B-1)
    (early : i≤7) (hit : T^[j] p=T^[i] (4*B-1)) : H<shortcutOddCount j p := by
  let n := 4*B-1
  let X := T^[7] n
  have binary : n=39+2^7*(9*k) := by dsimp only [n]; omega
  have endpt : X=76+2187*k := by
    dsimp only [X]
    rw [binary,shortcutIterate_add_pow,show T^[7] 39=76 by decide,show shortcutSlope 7 39=243 by decide]
    ring
  have mass : 128*X=243*n+251 := by omega
  have near : 64*X ≡ 2677 [MOD 3^(H+6)] := by
    have ph := phase.mul_left' 81
    rw [show 64*X = 81*(6*B-1)+85 by omega,show 2677=81*32+85 by decide]
    have e : 3^(H+6)=81*3^(H+2) := by rw [show H+6=4+(H+2) by omega,pow_add]; rfl
    rw [e]
    exact ph.add_right 85
  obtain ⟨w,len,route⟩ := words j p
  rw [hit] at route
  obtain ⟨v,clock,follow⟩ := words (7-i) (T^[i] n)
  have after : T^[7-i] (T^[i] n)=X := by dsimp only [X]; rw [←iterate_add_apply,Nat.sub_add_cancel early]
  rw [after] at follow
  have total : shortcutOddCount 7 n=5 := by
    apply Nat.pow_right_injective (by decide : 2≤3)
    change 3^shortcutOddCount 7 n=3^5
    rw [←shortcutSlope_eq_three_pow,binary,shortcutSlope_add_pow]
    decide
  have cost := (itinerary follow).2
  rw [clock] at cost
  have bound := shortcutOddCount_add i (7-i) n
  rw [Nat.add_sub_of_le early,total,cost] at bound
  have path := (route_append w v p X).mpr ⟨T^[i] n,route,follow⟩
  have expensive := seventh (by dsimp [n];omega : 23≤n) mass near cp cheap path
  rw [odds_append] at expensive
  have base := (itinerary route).2
  rw [len] at base
  omega

#print axioms seventh
#print axioms first_seven
end CollatzConjecture.OriginalRowZeroSevenTicks

import Collatz.Community.Ledger.OriginalSourceSlopeDeficit
import Collatz.Community.Ledger.RegistryPhysicalWords
import Collatz.Community.Ledger.RegistryCensusBelowTwentyCount
import Collatz.Community.Ledger.TriplingResistantTwoBlockNative

/-! The literal inclusive tests are leading-slope tests under the explicit
long power-gap hypothesis. The two short gap checks are integer computations. -/
namespace CollatzConjecture.OriginalExactSlopeTests

open Function FullHorizonOccupancy RegistryPhysicalWords
open TriplingPhysicalBitHorizonWords (Route route_iff odds offset odds_le)
open OriginalSparsePairedWords (odds_append offset_append)
open ResistantTwoBlockNative (forwardCheck forwardCheck_true)

/-- The long power separation, supplied as a hypothesis. -/
def LongGap : Prop :=
  ∀ i a M : ℕ, 128 ≤ i → a ≤ i →
    (M = 1 ∨ M = 196609 ∨ M = 9*196609) → M*3^a < 2^i →
    2*196609*i ≤ 3*(2^i - M*3^a)

private theorem odds_count (w : List Bool) : odds w = w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [odds, ih]

private theorem word_odds (i x : ℕ) : odds (bits i x) = shortcutOddCount i x :=
  (odds_count _).trans (bits_count i x)

private theorem word_route (i x : ℕ) : Route (bits i x) x (shortcutStep^[i] x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [bits, iterate_succ_apply]
    by_cases e : Even x
    · have h := Nat.even_iff.mp e
      have digit : decide (x%2=1) = false := decide_eq_false (by omega)
      rw [digit]
      refine ⟨shortcutStep x, ?_, ih _⟩
      rw [shortcutStep, ite_eq_left e]
      omega
    · have h := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp e)
      have digit : decide (x%2=1) = true := decide_eq_true h
      rw [digit]
      refine ⟨shortcutStep x, ?_, ih _⟩
      rw [shortcutStep, ite_eq_right e]
      omega

private theorem iterate_affine (i x : ℕ) :
    2^i * shortcutStep^[i] x = 3^(shortcutOddCount i x)*x + offset (bits i x) := by
  simpa only [bits_length, word_odds] using (route_iff ..).mp (word_route i x)

private theorem index_lower {i x : ℕ} (xp : 0 < x) (hi : i ≤ x.log2+1) :
    2^(i-1) ≤ x :=
  (Nat.le_log2 xp.ne').mp (by omega)

private theorem index_upper {i x : ℕ} (xp : 0 < x) (hi : i ≤ x.log2+1) :
    2^i ≤ 2*x := by
  cases i with
  | zero => simp; omega
  | succ i =>
    rw [pow_succ]
    have h : (2:ℕ)^i ≤ x := (Nat.le_log2 xp.ne').mp (by omega)
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem short_source_gap : ∀ (i a : Fin 128),
    2^(i.val-1) ≤ (3:ℕ)^a.val → 3^a.val < 2^i.val →
    3*(2^i.val-3^a.val) < 2*i.val →
    a.val*3^a.val < 3*2^(i.val-1)*(2^i.val-3^a.val) := by decide +kernel

private theorem live_iff_log (gap : LongGap) (x : ℕ) (xp : 0 < x) :
    Live x ↔ ∀ i ≤ x.log2+1, 2^i ≤ 3^(shortcutOddCount i x) := by
  constructor
  · intro live j hj
    by_contra! bad
    let E (i : ℕ) := 3^(shortcutOddCount i x) < 2^i
    have existsBad : ∃ i, E i := ⟨j,bad⟩
    let i := Nat.find existsBad
    let a := shortcutOddCount i x
    have hi : i ≤ x.log2+1 := (Nat.find_min' existsBad bad).trans hj
    have ha : a ≤ i := shortcutOddCount_le _ _
    have defic : 3^a < 2^i := Nat.find_spec existsBad
    have prior : ∀ k < (bits i x).length, 2^k ≤ 3^(odds ((bits i x).take k)) := by
      intro k hk
      have lt : k < i := by simpa only [bits_length] using hk
      rw [take_bits lt.le, word_odds]
      exact Nat.le_of_not_gt (Nat.find_min existsBad lt)
    have atClock := OriginalSourceSlopeDeficit.first_deficit (word_route i x)
      (live.2 i hi) (by simpa only [bits_length] using index_lower xp hi) prior
      (by simpa only [bits_length, word_odds] using defic)
    simp only [bits_length, word_odds] at atClock
    change 2^(i-1) ≤ 3^a ∧ 3*x*(2^i-3^a) ≤ a*3^a ∧
      3*(2^i-3^a) < 2*a at atClock
    have tiny : 3*(2^i-3^a) < 2*i := by omega
    have il : i < 128 := by
      by_contra! large
      have away := gap i a 1 large ha (Or.inl rfl) (by simpa using defic)
      simp only [one_mul] at away
      omega
    have table := short_source_gap ⟨i,il⟩ ⟨a,by omega⟩ atClock.1 defic tiny
    have bound := Nat.mul_le_mul_right (2^i-3^a) (Nat.mul_le_mul_left 3 (index_lower xp hi))
    exact (not_lt_of_ge (bound.trans atClock.2.1)) table
  · intro h
    refine ⟨xp, ?_⟩
    intro i hi
    have aff := iterate_affine i x
    have incr := Nat.mul_le_mul_right x (h i hi)
    apply Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos i)
    omega

/-- The live-source test at the original inclusive bit-length horizon. -/
theorem live_iff_leading (gap : LongGap) {x : ℕ} (xp : 0 < x) :
    Live x ↔ ∀ i ≤ x.size, 2^i ≤ 3^(shortcutOddCount i x) := by
  rw [RegistryCensusBelowTwenty.size_eq_log2_succ xp]
  exact live_iff_log gap x xp

private theorem scaled_offset (C : ℕ) (w : List Bool)
    (prior : ∀ i < w.length, 2^i ≤ C*3^(odds (w.take i))) :
    3 * offset w ≤ C * odds w * 3^(odds w) := by
  induction w using List.reverseRecOn with
  | nil => simp [TriplingPhysicalBitHorizonWords.offset, odds]
  | append_singleton w b ih =>
    have earlier : ∀ i < w.length, 2^i ≤ C*3^(odds (w.take i)) := by
      intro i hi
      have h := prior i (by simp; omega)
      rwa [List.take_append_of_le_length hi.le] at h
    have last : 2^w.length ≤ C*3^(odds w) := by
      have h := prior w.length (by simp)
      simpa only [List.take_append_of_le_length (le_refl w.length), List.take_length] using h
    have acc := ih earlier
    rw [odds_append, offset_append]
    cases b
    · simpa only [show odds [false] = 0 by decide, show offset [false] = 0 by decide,
        add_zero, pow_zero, one_mul, mul_zero] using acc
    · simp only [show odds [true] = 1 by decide, show offset [true] = 1 by decide,
        mul_one, pow_succ]
      nlinarith only [last, acc]

private theorem odds_take_le (w : List Bool) (k : ℕ) : odds (w.take k) ≤ odds w := by
  have h := congrArg odds (List.take_append_drop k w)
  rw [odds_append] at h
  omega

private def armPrice (upper : Bool) : ℕ := if upper then 9*196609 else 196609

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem short_forward_gap : ∀ (upper : Bool) (i a : Fin 128),
    2^(i.val-1) ≤ armPrice upper*3^a.val → armPrice upper*3^a.val < 2^i.val →
    3*(2^i.val-armPrice upper*3^a.val) < 2*196609*i.val →
    196609*a.val*(armPrice upper*3^a.val) ≤
      3*2^(i.val-1)*(2^i.val-armPrice upper*3^a.val) := by decide +kernel

private theorem no_equal_price (upper : Bool) (i a : ℕ) :
    armPrice upper*3^a ≠ 2^i := by
  cases i with
  | zero =>
    have two : 1 < armPrice upper := by cases upper <;> decide
    have pos : 0 < (3:ℕ)^a := by positivity
    have ge := Nat.le_mul_of_pos_right (armPrice upper) pos
    simp only [pow_zero]
    omega
  | succ i =>
    have p : Odd (armPrice upper) := by cases upper <;> decide
    have oddPower : Odd ((3:ℕ)^a) := (by decide : Odd (3:ℕ)).pow
    have h := Nat.odd_iff.mp (p.mul oddPower)
    have e : (2:ℕ)^(i+1)%2 = 0 := by rw [pow_succ]; omega
    intro eq
    omega

private theorem paid_affine {B m c : ℕ} (i : ℕ) (hx : (m*B-c)+c=m*B) :
    2^i*(196609*shortcutStep^[i] (m*B-c))+
        (196609*3^(shortcutOddCount i (m*B-c)))*c =
      (m*196609*3^(shortcutOddCount i (m*B-c)))*B+
        196609*offset (bits i (m*B-c)) := by
  have aff := iterate_affine i (m*B-c)
  calc
    _ = 196609*(2^i*shortcutStep^[i] (m*B-c)+3^(shortcutOddCount i (m*B-c))*c) := by ring
    _ = 196609*(3^(shortcutOddCount i (m*B-c))*((m*B-c)+c)+offset (bits i (m*B-c))) := by
      rw [aff]
      ring
    _ = _ := by rw [hx]; ring

private theorem leading_of_payment {B m c : ℕ} (bp : 0 < B)
    (kind : (m=1 ∧ c=0) ∨ (m=9 ∧ c=1)) (i : ℕ) (hi : i ≤ B.log2+1)
    (paid : 196609*shortcutStep^[i] (m*B-c) ≤ B) :
    m*196609*3^(shortcutOddCount i (m*B-c)) < 2^i := by
  let S := (3:ℕ)^(shortcutOddCount i (m*B-c))
  let A := m*196609*S
  let D := (2:ℕ)^i
  have hx : (m*B-c)+c=m*B := by rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have affine := paid_affine i hx
  change D*(196609*shortcutStep^[i] (m*B-c))+(196609*S)*c =
    A*B+196609*offset (bits i (m*B-c)) at affine
  have up := Nat.mul_le_mul_left D paid
  have rel : A*B ≤ D*B+(196609*S)*c := by omega
  have ne : A ≠ D := by
    rcases kind with ⟨hm,_⟩ | ⟨hm,_⟩
    · have price : m*196609 = armPrice false := by rw [hm]; rfl
      change (m*196609)*3^(shortcutOddCount i (m*B-c)) ≠ 2^i
      rw [price]
      exact no_equal_price false i _
    · have price : m*196609 = armPrice true := by rw [hm]; rfl
      change (m*196609)*3^(shortcutOddCount i (m*B-c)) ≠ 2^i
      rw [price]
      exact no_equal_price true i _
  by_contra! bad
  change D ≤ A at bad
  have bigger : D < A := lt_of_le_of_ne bad (Ne.symm ne)
  let d := A-D
  have dA : A = D+d := by dsimp [d]; omega
  have dp : 0 < d := by dsimp [d]; omega
  have bound : d*B ≤ (196609*S)*c := by
    rw [dA, Nat.add_mul] at rel
    omega
  rcases kind with ⟨hm,hc⟩ | ⟨hm,hc⟩
  · rw [hc, mul_zero] at bound
    have : 0 < d*B := Nat.mul_pos dp bp
    omega
  · rw [hc, mul_one] at bound
    have nine := Nat.mul_le_mul_left 9 bound
    have price : 9*(196609*S)=A := by dsimp [A]; rw [hm]; ring
    rw [price] at nine
    have dd : d ≤ d*B := Nat.le_mul_of_pos_right _ bp
    have bb : B ≤ d*B := Nat.le_mul_of_pos_left _ dp
    have dlim : D ≤ 2*B := index_upper bp hi
    omega

private theorem payment_of_leading (gap : LongGap) {B m c : ℕ} (bp : 0 < B)
    (kind : (m=1 ∧ c=0) ∨ (m=9 ∧ c=1))
    (lead : ∃ j ≤ B.log2+1, m*196609*3^(shortcutOddCount j (m*B-c)) < 2^j) :
    ∃ i ≤ B.log2+1, 0 < shortcutStep^[i] (m*B-c) ∧ 196609*shortcutStep^[i] (m*B-c) ≤ B := by
  let x := m*B-c
  let C := m*196609
  have xp : 0 < x := by dsimp [x]; rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have hx : (m*B-c)+c=m*B := by rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  let E (i : ℕ) := C*3^(shortcutOddCount i x) < 2^i
  obtain ⟨j,hj,pj⟩ := lead
  have ex : ∃ k, E k := ⟨j,pj⟩
  let i := Nat.find ex
  have hi : i ≤ B.log2+1 := (Nat.find_min' ex pj).trans hj
  let w := bits i x
  let a := shortcutOddCount i x
  let S := (3:ℕ)^a
  let A := C*S
  let D := (2:ℕ)^i
  let d := D-A
  have op : A < D := Nat.find_spec ex
  have ip : 0 < i := by
    have cpos : 1 ≤ C := by dsimp [C]; rcases kind with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    by_contra! h
    have iz : i=0 := by omega
    have aux : C*3^(shortcutOddCount 0 x) < (2:ℕ)^0 := by
      change C*3^(shortcutOddCount i x) < 2^i at op
      rwa [iz] at op
    have mul : C ≤ C*3^(shortcutOddCount 0 x) := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [pow_zero] at aux
    omega
  have prior : ∀ k < w.length, 2^k ≤ C*3^(odds (w.take k)) := by
    intro k hk
    have lt : k < i := by simpa only [w,bits_length] using hk
    change 2^k ≤ C*3^(odds ((bits i x).take k))
    rw [take_bits lt.le, word_odds]
    exact Nat.le_of_not_gt (Nat.find_min ex lt)
  have short : 2^(i-1) ≤ A := by
    have pre := prior (i-1) (by simpa only [w,bits_length] using (show i-1 < i by omega))
    have power := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (odds_take_le w (i-1))
    have mult := Nat.mul_le_mul_left C power
    change 2^(i-1) ≤ C*3^(odds (w.take (i-1))) at pre
    have h := pre.trans mult
    simpa only [w,word_odds] using h
  have ha : a ≤ i := shortcutOddCount_le _ _
  have eqn := paid_affine i hx
  change D*(196609*shortcutStep^[i] x)+(196609*S)*c =
    A*B+196609*offset w at eqn
  have affine := iterate_affine i x
  change D*shortcutStep^[i] x = S*x+offset w at affine
  have xpos : 0 < shortcutStep^[i] x := by
    by_contra! h
    have zero : shortcutStep^[i] x = 0 := by omega
    rw [zero,mul_zero] at affine
    have : 0 < S*x := Nat.mul_pos (by dsimp [S]; positivity) xp
    omega
  refine ⟨i,hi,xpos,?_⟩
  by_contra! miss
  change B < 196609*shortcutStep^[i] x at miss
  have miss' := Nat.mul_lt_mul_of_pos_left miss (show 0<D by dsimp [D]; positivity)
  have first : D*B < A*B+196609*offset w := by omega
  have dD : D = A+d := by dsimp [d]; omega
  rw [dD,Nat.add_mul] at first
  have dd : d*B < 196609*offset w := by omega
  have o := scaled_offset C w prior
  have o' : 3*offset w ≤ a*A := by
    change 3*offset w ≤ a*(C*3^a)
    have o'' : 3*offset w ≤ C*a*3^a := by simpa only [w,word_odds] using o
    exact o''.trans_eq (by ring)
  have pr : 3*B*d < 196609*a*A := calc
    _ = 3*(d*B) := by ring
    _ < 3*(196609*offset w) := Nat.mul_lt_mul_of_pos_left dd (by decide)
    _ = 196609*(3*offset w) := by ring
    _ ≤ 196609*(a*A) := Nat.mul_le_mul_left _ o'
    _ = _ := by ring
  have overall : 196609*a*A ≤ (2*196609*i)*B := by
    have one : 196609*a ≤ 196609*i := Nat.mul_le_mul_left _ ha
    have two : A ≤ 2*B := op.le.trans (index_upper bp hi)
    have h := Nat.mul_le_mul one two
    exact h.trans_eq (by ring)
  have product : (3*d)*B < (2*196609*i)*B := by
    rw [show (3*d)*B = 3*B*d by ring]
    exact pr.trans_le overall
  have tiny : 3*d < 2*196609*i := Nat.lt_of_mul_lt_mul_right product
  have il : i < 128 := by
    by_contra! large
    have valid : C=1 ∨ C=196609 ∨ C=9*196609 := by
      dsimp [C]
      rcases kind with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
    have h := gap i a C large ha valid op
    change 2*196609*i ≤ 3*d at h
    omega
  let upper : Bool := if m=1 then false else true
  have price : C = armPrice upper := by
    rcases kind with ⟨hm,_⟩ | ⟨hm,_⟩ <;> simp [C, upper, hm, armPrice]
  have Ae : A = armPrice upper*3^a := by
    change C*3^a = _
    rw [price]
  have de : d = 2^i-armPrice upper*3^a := by
    change 2^i-A = _
    rw [Ae]
  have short' : 2^(i-1) ≤ armPrice upper*3^a := Ae ▸ short
  have op' : armPrice upper*3^a < 2^i := Ae ▸ op
  have tiny' : 3*(2^i-armPrice upper*3^a) < 2*196609*i := de ▸ tiny
  have small := short_forward_gap upper ⟨i,il⟩ ⟨a,by omega⟩ short' op' tiny'
  change 196609*a*(armPrice upper*3^a) ≤ 3*2^(i-1)*(2^i-armPrice upper*3^a) at small
  rw [← Ae] at small
  change 196609*a*A ≤ 3*2^(i-1)*d at small
  have impossible := small.trans (Nat.mul_le_mul_right d
    (Nat.mul_le_mul_left 3 (index_lower bp hi)))
  exact (not_lt_of_ge impossible) pr

private theorem forward_exact (gap : LongGap) {B m c : ℕ} (bp : 0 < B)
    (kind : (m=1 ∧ c=0) ∨ (m=9 ∧ c=1)) :
    forwardCheck B (m*B-c) = true ↔
      ∃ i ≤ B.log2+1, m*196609*3^(shortcutOddCount i (m*B-c)) < 2^i := by
  rw [forwardCheck_true]
  constructor
  · rintro ⟨i,hi,_,paid⟩
    exact ⟨i,hi,leading_of_payment bp kind i hi paid⟩
  · exact payment_of_leading gap bp kind

/-- Exact lower-arm price test at its original clock. -/
theorem lower_forward_iff (gap : LongGap) {B : ℕ} (bp : 0 < B) :
    forwardCheck B B = true ↔
      ∃ i ≤ B.log2+1, 196609*3^(shortcutOddCount i B) < 2^i := by
  simpa only [one_mul, Nat.sub_zero] using forward_exact gap bp
    (show (1=1 ∧ 0=0) ∨ (1=9 ∧ 0=1) from Or.inl ⟨rfl,rfl⟩)

/-- Exact upper-arm price test at its original clock. -/
theorem upper_forward_iff (gap : LongGap) {B : ℕ} (bp : 0 < B) :
    forwardCheck B (9*B-1) = true ↔
      ∃ i ≤ B.log2+1, (9*196609)*3^(shortcutOddCount i (9*B-1)) < 2^i :=
  forward_exact gap bp (Or.inr ⟨rfl,rfl⟩)

end CollatzConjecture.OriginalExactSlopeTests

#print axioms CollatzConjecture.OriginalExactSlopeTests.live_iff_leading
#print axioms CollatzConjecture.OriginalExactSlopeTests.lower_forward_iff
#print axioms CollatzConjecture.OriginalExactSlopeTests.upper_forward_iff

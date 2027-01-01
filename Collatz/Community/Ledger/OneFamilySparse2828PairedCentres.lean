import Collatz.Community.Ledger.OneFamilySparseTwoSiblings
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparse2828PairedCentres
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Numerator slope and intercept of the shifted shortcut word.
True is an odd step. The denominator is two to the word length. -/
def slope : List Bool → ℕ
  | [] => 1
  | b::w => (if b then 3 else 1) * slope w

def offset : List Bool → ℕ
  | [] => 0
  | b::w => 2 * offset w + (if b then 0 else slope w)

private theorem slope_parity (w : List Bool) : slope w % 2 = 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [slope,Nat.mul_mod,ih]

private theorem forced {a k b c : ℕ} (odd : a%2=1)
    (h : a*b+2*k=2*c) : b%2=0 := by
  have hh := congrArg (fun x : ℕ => x%2) h
  simpa [Nat.add_mod,Nat.mul_mod,odd] using hh

/-- An integer output of the rational word forces its actual shortcut parities. -/
theorem authentic (w : List Bool) (x b : ℕ)
    (eqn : slope w*(x+1)+offset w=2^w.length*(b+1)) :
    shortcutStep^[w.length] x=b := by
  induction w generalizing x with
  | nil => simpa [slope,offset] using eqn
  | cons bit w ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    apply ih
    simp only [slope, offset, List.length_cons, pow_succ] at eqn
    cases bit with
    | false =>
      simp only [Bool.false_eq_true,ite_false,one_mul] at eqn
      have rearr : slope w*(x+2)+2*offset w=2*(2^w.length*(b+1)) := by
        calc
          _ = slope w*(x+1)+(2*offset w+slope w) := by ring
          _ = _ := eqn.trans (by ring)
      have parity := forced (slope_parity w) rearr
      have hp : Even x := by rw [Nat.even_iff]; omega
      have step : 2*(shortcutStep x+1)=x+2 := by simp only [shortcutStep,if_pos hp]; omega
      rw [←step] at rearr
      have half : 2*(slope w*(shortcutStep x+1)+offset w)=2*(2^w.length*(b+1)) :=
        (by ring : 2*(slope w*(shortcutStep x+1)+offset w)=slope w*(2*(shortcutStep x+1))+2*offset w).trans rearr
      omega
    | true =>
      simp only [ite_true, Nat.add_zero] at eqn
      have rearr : slope w*(3*(x+1))+2*offset w=2*(2^w.length*(b+1)) := by
        calc
          _ = 3*slope w*(x+1)+(2*offset w) := by ring
          _ = _ := eqn.trans (by ring)
      have parity := forced (slope_parity w) rearr
      have hp : ¬Even x := by rw [Nat.even_iff]; omega
      have step : 2*(shortcutStep x+1)=3*(x+1) := by simp only [shortcutStep,if_neg hp]; omega
      rw [←step] at rearr
      have half : 2*(slope w*(shortcutStep x+1)+offset w)=2*(2^w.length*(b+1)) :=
        (by ring : 2*(slope w*(shortcutStep x+1)+offset w)=slope w*(2*(shortcutStep x+1))+2*offset w).trans rearr
      omega

private theorem along {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ h x : ℕ, P x ↔ P (shortcutStep^[h] x)
  | 0, _ => Iff.rfl
  | h+1, x => by rw [Function.iterate_succ_apply]; exact (inv x).trans (along inv h _)

/-- A ternary divisibility check, a positive centre gap, and a slope bound. -/
def Valid (w : List Bool) (target f : ℕ) : Prop :=
  offset w < 2^w.length*(target+1) ∧
  slope w ∣ 2^w.length*(target+1)-offset w ∧
  196609*f*2^w.length ≤ slope w

private theorem fund {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (B target f : ℕ) (tail : List Bool)
    (price : TriplingAgreementBelowWith V P B)
    (bound : target+1 ≤ f*(B+1)) (ok : Valid (true::tail) target f) :
    P target ↔ P 1 := by
  let w := true::tail
  obtain ⟨gap,div,fee⟩ := ok
  obtain ⟨k,hk⟩ := div
  have eqn : slope w*k+offset w=2^w.length*(target+1) := by
    change slope (true::tail)*k+offset (true::tail)=2^(true::tail).length*(target+1)
    rw [←hk, Nat.sub_add_cancel (Nat.le_of_lt gap)]
  have kpos : 0<k := by
    by_contra! hz
    have h0 : k=0 := by omega
    rw [h0,Nat.mul_zero] at eqn
    change offset w < 2^w.length*(target+1) at gap
    omega
  have step := authentic w (k-1) target (by rwa [Nat.sub_add_cancel kpos] )
  have even : k%2=0 := by
    have p := congrArg (fun v : ℕ => v%2) eqn
    simpa [w,slope,offset,Nat.add_mod,Nat.mul_mod,slope_parity,pow_succ] using p
  have kp : 0<k-1 := by omega
  have bound' := Nat.mul_le_mul_left (2^w.length) bound
  have fk := Nat.mul_le_mul_right k fee
  change 196609*f*2^w.length*k ≤ slope w*k at fk
  have common : (f*2^w.length)*(196609*k) ≤ (f*2^w.length)*(B+1) := by
    calc
      _ = 196609*f*2^w.length*k := by ring
      _ ≤ slope w*k := fk
      _ ≤ 2^w.length*(target+1) := by omega
      _ ≤ _ := bound'.trans_eq (by ring)
  have fpos : 0<f := by
    cases f with
    | zero => simp at bound
    | succ z => exact Nat.succ_pos _
  have pos : 0 < f*2^w.length := Nat.mul_pos fpos (Nat.pow_pos (by decide))
  have cash0 : 196609*k ≤ B+1 := (Nat.le_of_mul_le_mul_left common pos)
  have wallet : B≤V B := by unfold V rank; split <;> omega
  have cash : 196609*(k-1) ≤ V B := by omega
  have pf := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv price kp cash
  have move := along inv w.length (k-1)
  rw [step] at move
  exact move.symm.trans pf

/-- Original payment for a positive buyer from two arithmetic word checks. -/
theorem original {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (B : ℕ) (lower upper : List Bool) (price : TriplingAgreementBelowWith V P B)
    (lo : Valid (true::lower) B 1) (hi : Valid (true::upper) (9*B-1) 9) : Q P B := by
  exact (fund inv B B 1 lower price (by omega) lo).trans
    (fund inv B (9*B-1) 9 upper price (by omega) hi).symm

/-- Conditions at the initial buyer and the increment of a physical affine line. -/
def OnLine (w : List Bool) (a d f : ℕ) : Prop :=
    Valid w a f ∧ slope w ∣ 2^w.length*d

private theorem valid_lifts (w : List Bool) (a d f j : ℕ) (ok : OnLine w a d f) :
    Valid w (a+d*j) f := by
  obtain ⟨⟨gap,base,fee⟩,step⟩ := ok
  obtain ⟨x,hx⟩ := base
  obtain ⟨y,hy⟩ := step
  have total : 2^w.length*(a+d*j+1) =
      2^w.length*(a+1)+(2^w.length*d)*j := by ring
  refine ⟨by omega, ⟨x+y*j,?_⟩,fee⟩
  rw [Nat.mul_add (slope w) x (y*j),←Nat.mul_assoc (slope w) y j,←hy]
  omega

theorem original_line {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (b d j : ℕ) (lower upper : List Bool) (pos : 0<b)
    (price : TriplingAgreementBelowWith V P (b+d*j))
    (lo : OnLine (true::lower) b d 1) (hi : OnLine (true::upper) (9*b-1) (9*d) 9) :
    Q P (b+d*j) := by
  apply original inv _ lower upper price (valid_lifts _ _ _ _ j lo)
  have top : 9*(b+d*j)-1=9*b-1+(9*d)*j := by rw [Nat.mul_add,←Nat.mul_assoc]; omega
  rw [top]
  exact valid_lifts _ _ _ _ j hi

/-- Words are encoded from the physical initial state to its final receiver.
Bit i encodes the i-th shortcut, with odd equal to true. -/
def bits (h code : ℕ) : List Bool := (List.range h).map code.testBit

/-- The 41 return letters of the two exceptional original buyer charts. -/
def letters : List (ℕ × ℕ × ℕ) := [
  (73584, 2959, 57391),
  (73800, 2919, 57399),
  (78120, 3015, 57879),
  (78444, 2995, 57883),
  (79656, 3527, 55319),
  (79980, 3507, 55323),
  (84924, 3043, 58123),
  (85410, 3033, 58125),
  (86460, 3555, 55563),
  (86946, 3545, 55565),
  (95130, 3057, 58245),
  (95859, 3052, 58246),
  (96666, 3569, 55685),
  (97395, 3564, 55686),
  (110376, 34247, 61463),
  (110439, 3064, 58306),
  (110700, 34227, 61467),
  (111975, 3576, 55746),
  (117180, 34275, 61707),
  (117666, 34265, 61709),
  (119484, 34531, 60427),
  (119970, 34521, 60429),
  (127386, 34289, 61829),
  (128115, 34284, 61830),
  (129690, 34545, 60549),
  (130419, 34540, 60550),
  (142695, 34296, 61890),
  (144999, 34552, 60610),
  (165564, 49891, 63499),
  (166050, 49881, 63501),
  (175770, 49905, 63621),
  (176499, 49900, 63622),
  (179226, 50033, 62981),
  (179955, 50028, 62982),
  (191079, 49912, 63682),
  (194535, 50040, 63042),
  (248346, 57713, 64517),
  (249075, 57708, 64518),
  (263655, 57720, 64578),
  (268839, 57784, 64258),
  (372519, 61624, 65026)]

theorem letters_checked : letters.length=41 ∧
    (letters.map (fun k => k.1 % 6561)).Nodup ∧
    letters.all (fun k =>
      let lo := bits 16 k.2.1
      let hi := bits 16 k.2.2
      k.1%6561!=0 && slope lo==6561 && slope hi==6561 &&
        offset lo==k.1 && offset hi==3*k.1)=true := by decide +kernel

/-- Construct the forward path from the interval sender. The caller's selected
digits are stored outermost first, so the inner return acts first. -/
def tailWord (upperRail : Bool) (digits : List (ℕ × ℕ × ℕ))
    (extraOdds h gate : ℕ) : List Bool :=
  List.replicate extraOdds true ++
  digits.reverse.flatMap (fun k => bits 16 (if upperRail then k.2.2 else k.2.1)) ++ bits h gate

def buyer (u : ℕ) := 378082666+339738624*u


/-- Original q2828 payment at every lift of any numerically validated
paired-word cell. The hypotheses are finite arithmetic in the selected word. -/
theorem selected_line {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (u du r d extraL extraU h gateL gateU j : ℕ) (swapped : Bool)
    (digits : List (ℕ × ℕ × ℕ))
    (lo : OnLine (true :: tailWord swapped digits extraL h gateL)
      (buyer (u+du*r)) (339738624*du*3^d) 1)
    (hi : OnLine (true :: tailWord (!swapped) digits extraU h gateU)
      (9*buyer (u+du*r)-1) (9*(339738624*du*3^d)) 9)
    (below : TriplingAgreementBelowWith V P (buyer (u+du*(r+3^d*j)))) :
    Q P (buyer (u+du*(r+3^d*j))) := by
  have eqn : buyer (u+du*(r+3^d*j)) =
      buyer (u+du*r)+(339738624*du*3^d)*j := by unfold buyer; ring
  rw [eqn] at below ⊢
  exact original_line inv _ _ _ _ _ (by unfold buyer; omega) below lo hi

theorem issuer7461_empty {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (52333+59049*(401067623478668305492+3^44*j)))) :
    Q P (buyer (52333+59049*(401067623478668305492+3^44*j))) := by
  have hb : buyer (52333+59049*(401067623478668305492+3^44*j))=8045908239328026994482892499391850+19755711635374713696091022039187456*j := by unfold buyer; omega
  rw [hb] at below ⊢
  apply original_line inv _ _ _ (tailWord true [] 35 38 21411720045) (tailWord false [] 32 38 145414811641) (by decide) below
  · unfold OnLine Valid
    decide +kernel
  · unfold OnLine Valid
    decide +kernel

theorem issuer7461_one {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (52333+59049*(1157593988994878582698099015+3^58*j)))) :
    Q P (buyer (52333+59049*(1157593988994878582698099015+3^58*j))) := by
  have hb : buyer (52333+59049*(1157593988994878582698099015+3^58*j))=23222754639395298139686332853291206645098+94490956324936558992278779591750387236864*j := by unfold buyer; omega
  rw [hb] at below ⊢
  apply original_line inv _ _ _ (tailWord true [( 73584, 2959, 57391)] 41 38 21411720045) (tailWord false [( 73584, 2959, 57391)] 38 38 145414811641) (by decide) below
  · unfold OnLine Valid
    decide +kernel
  · unfold OnLine Valid
    decide +kernel

theorem issuer12217_empty {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (5958+6561*(54126390672084890126+3^42*j)))) :
    Q P (buyer (5958+6561*(54126390672084890126+3^42*j))) := by
  have hb : buyer (5958+6561*(54126390672084890126+3^42*j))=120649084033463866491652817884522+243897674510798934519642247397376*j := by unfold buyer; omega
  rw [hb] at below ⊢
  apply original_line inv _ _ _ (tailWord false [] 37 28 20110073) (tailWord true [] 39 28 142036589) (by decide) below
  · unfold OnLine Valid
    decide +kernel
  · unfold OnLine Valid
    decide +kernel

theorem issuer12217_one {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (5958+6561*(273624927872614451329190735+3^56*j)))) :
    Q P (buyer (5958+6561*(273624927872614451329190735+3^56*j))) := by
  have hb : buyer (5958+6561*(273624927872614451329190735+3^56*j))=609916835514758344490715253862346331498+1166555016357241469040478760391980089344*j := by unfold buyer; omega
  rw [hb] at below ⊢
  apply original_line inv _ _ _ (tailWord false [( 73584, 2959, 57391)] 42 28 20110073) (tailWord true [( 73584, 2959, 57391)] 45 28 142036589) (by decide) below
  · unfold OnLine Valid
    decide +kernel
  · unfold OnLine Valid
    decide +kernel

theorem issuer12217_separate {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (5958+6561*(19359434080455287708+3^42*j)))) :
    Q P (buyer (5958+6561*(19359434080455287708+3^42*j))) := by
  have hb : buyer (5958+6561*(19359434080455287708+3^42*j))=43152664720682468477490602513770+243897674510798934519642247397376*j := by unfold buyer; omega
  rw [hb] at below ⊢
  apply original_line inv _ _ _ (tailWord false [] 33 29 40220157) (tailWord true [] 38 29 284088685) (by decide) below
  · unfold OnLine Valid
    decide +kernel
  · unfold OnLine Valid
    decide +kernel

#print axioms letters_checked
#print axioms original_line
#print axioms selected_line
#print axioms issuer7461_empty
#print axioms issuer7461_one
#print axioms issuer12217_empty
#print axioms issuer12217_one
#print axioms issuer12217_separate
end CollatzConjecture.OneFamilySparse2828PairedCentres

import Collatz.Community.Ledger.TriplingJointClock26Width150
/-! Both width-149 parent comparisons on a quarter of the odd cofactors.
All prices are taken at the original parent. The terminal fee is 869. -/
namespace CollatzConjecture.TriplingWidth149Quarter
open Function TriplingAffineRoute

private def codes (s : String) := s.toList.map fun c => match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

/- At residue 19, the first terminal y=(S+106)/288 has a further light gate
(64y-13)/81 whose lower arm reaches (4y+2)/9 in four shortcuts.
At residue 27 write a=(w+6)/64, with w=170580214+4*3^109*l.
The gate (128a-14)/9 links 4a-1 to a/2 in 2, 7 and 8 shortcuts. -/
private def word (r : ℕ) := codes (match r with
  | 3 => "OHHHODDIIDIDIIDDDDDIDDIIIIDIDDDDIIIDIIIIDIIDIIDIIDIIIIDIIDDIIIIIIIIDIIDDIIDROOOOHOHHOOHOHOHOOOOOOHHHHOHOOHHOHOHOHHHHH"
  | 11 => "OHHODDDDIDIIIDDIRHOOOHOOHHHHHODDIIDIIDDIIIDIDIDIIDGOHHHOHOHOOHHIDDDIDDDIDDIDIIDDDIIDIIIIIIDDIIIRHHHOOOOHHOHHHHHHOOHHHOHOHOOHOHHHO"
  | 19 => "OHHHHIIDDDIDIRHOROOHH"
  | 27 => "OHHODDDDIDIIIDDIRHOOOHOOHHHHHHIDDDDIDIRHOHOHHHH"
  | _ => "")

private def parent : Bool → ℕ → ℕ
  | false,q => 2^30*(3+2^149*q)
  | true,q => 2^31*(1+2^149*q)
private def grade : Bool → ℕ → ℕ
  | false,q => q
  | true,q => 3*q
private def landing (l : ℕ) := 1151416450+3^112*l
private def parentRay (second : Bool) (r : ℕ) : Form :=
  (parent second r,if second then 2^180*32 else 2^179*32)
private def landingRay (second : Bool) (r : ℕ) : Form :=
  (landing (grade second r),if second then 3^113*32 else 3^112*32)

set_option maxRecDepth 8192 in
private theorem upper_landing (b : Bool) (q : ℕ) :
    shortcutStep^[if b then 180 else 179] (9*parent b q-1)=landing (grade b q) := by
  cases b with
  | false =>
    change shortcutStep^[179] (9*(2^30*(3+2^149*q))-1)=landing q
    rw [show 9*(2^30*(3+2^149*q))-1=28991029247+2^179*(9*q) by omega,
      shortcutIterate_add_pow,show shortcutStep^[179] 28991029247=1151416450 by decide,
      show shortcutSlope 179 28991029247=3^110 by decide]
    unfold landing; ring
  | true =>
    change shortcutStep^[180] (9*(2^31*(1+2^149*q))-1)=landing (3*q)
    rw [show 9*(2^31*(1+2^149*q))-1=19327352831+2^180*(9*q) by omega,
      shortcutIterate_add_pow,show shortcutStep^[180] 19327352831=1151416450 by decide,
      show shortcutSlope 180 19327352831=3^111 by decide]
    unfold landing; ring

/- Residues 3 and 19 use z=(N−1)/4 and the light cap 6z; here Tz=T³N.
Residues 11 and 27 use z=TN and the light cap z. All four caps are below B. -/
private def first (b : Bool) (r : ℕ) := decide (grade b r%16=3)
private def seed (b : Bool) (r : ℕ) : Form :=
  let x:=landingRay b r
  if first b r then ((x.1-1)/4,x.2/4) else ((3*x.1+1)/2,3*x.2/2)
private def factor (b : Bool) (r : ℕ) : ℕ := if first b r then 6 else 1
private def cap (b : Bool) (r : ℕ) : Form :=
  (factor b r*(seed b r).1,factor b r*(seed b r).2)
private def path (b : Bool) (r : ℕ) :=
  codes (if first b r then "ODDI" else "I") ++ word (grade b r%32)
private def clockN (b : Bool) (r : ℕ) : ℕ := if first b r then 3 else 1
private def clockSeed (b : Bool) (r : ℕ) : ℕ := if first b r then 1 else 0
private def track (x : Form) (h : ℕ) : Form :=
  (shortcutStep^[h] x.1,shortcutSlope h x.1*(x.2/2^h))

private theorem track_value (x : Form) (h k : ℕ) (dvd : 2^h ∣ x.2) :
    shortcutStep^[h] (value x k)=value (track x h) k := by
  unfold value track
  rw [show x.1+x.2*k=x.1+2^h*(x.2/2^h*k) by
    rw [←Nat.mul_assoc,Nat.mul_div_cancel' dvd], shortcutIterate_add_pow]
  ring

private theorem rows (b : Bool) (r : ℕ)
    (hr : if b then (r=1 ∨ r=9 ∨ r=17 ∨ r=25) else (r=3 ∨ r=11 ∨ r=19 ∨ r=27)) :
    checkIntervalRoute (seed b r).1 (seed b r).2 (factor b r) 869 (path b r)=true ∧
    light (cap b r)=true ∧ (cap b r).1<(parentRay b r).1 ∧ (cap b r).2≤(parentRay b r).2 ∧
    2^(clockN b r) ∣ (landingRay b r).2 ∧ 2^(clockSeed b r) ∣ (seed b r).2 ∧
    track (landingRay b r) (clockN b r)=track (seed b r) (clockSeed b r) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr <;>
    rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem iterate_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y h : ℕ} (same : shortcutStep^[h] x=y) : P x ↔ P y := by
  subst y; induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem width149 (b : Bool) (q : ℕ)
    (modulo : q%8=if b then 1 else 3)
    {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    (below : TriplingAgreementBelowWith W P (parent b q)) :
    P (parent b q) ↔ P (9*parent b q-1) := by
  let r:=q%32; let k:=q/32
  have rep : q=r+32*k := (Nat.mod_add_div q 32).symm
  have root : value (parentRay b r) k=parent b q := by
    conv_rhs => rw [rep]
    cases b <;> simp only [value,parentRay,parent,Bool.false_eq_true,↓reduceIte] <;> ring
  have arm : value (landingRay b r) k=landing (grade b q) := by
    conv_rhs => rw [rep]
    cases b <;> simp only [value,landingRay,landing,grade,Bool.false_eq_true,↓reduceIte] <;> ring
  have rr : if b then (r=1 ∨ r=9 ∨ r=17 ∨ r=25) else (r=3 ∨ r=11 ∨ r=19 ∨ r=27) := by
    have small : r<32 := Nat.mod_lt _ (by decide)
    have low : r%8=q%8 := Nat.mod_mod_of_dvd q (by decide)
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at modulo ⊢ <;> omega
  obtain ⟨row,lightCap,ha,hs,ndiv,zdiv,meeting⟩ := rows b r rr
  have capValue : value (cap b r) k=factor b r*value (seed b r) k := by
    unfold cap value; ring
  have small : value (cap b r) k < parent b q := by
    rw [←root]; change (cap b r).1+(cap b r).2*k<(parentRay b r).1+(parentRay b r).2*k
    exact Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_right k hs)
  have ge := (extendedTriplingWeight_ge (parent b q)).trans (hw.1 _)
  have paid : TriplingAgreementBelowWith W P (factor b r*value (seed b r) k) := by
    rw [←capValue]; intro c pc mc hc
    exact below c pc mc (hc.trans ((light_sound hw lightCap k).trans_lt (small.trans_le ge)))
  obtain ⟨y,hy,price,labels⟩ := interval_route_sound hp hw row k paid
  have start := (iterate_label hp (track_value (landingRay b r) (clockN b r) k ndiv)).trans
    (by rw [meeting]; exact (iterate_label hp (track_value (seed b r) (clockSeed b r) k zdiv)).symm :
      P (value (track (landingRay b r) (clockN b r)) k) ↔ P (value (seed b r) k))
  rw [arm] at start
  have raw : 869*y<value (cap b r) k := by rw [capValue]; exact price
  have upper := (iterate_label hp (upper_landing b q)).trans
    (start.trans (labels.trans (TriplingDescentWords.initial_interval hp hw below hy
      (raw.trans (small.trans_le ge)))))
  apply Iff.trans _ upper.symm
  cases b with
  | false =>
    exact (iterate_label hp (shortcutFork_halvings 30 (3+2^149*q))).trans
      (TriplingDescentWords.initial_interval hp hw below (by positivity)
        (lt_of_lt_of_le (by change 869*(3+2^149*q)<2^30*(3+2^149*q); omega) ge))
  | true =>
    exact (iterate_label hp (shortcutFork_halvings 31 (1+2^149*q))).trans
      (TriplingDescentWords.initial_interval hp hw below (by positivity)
        (lt_of_lt_of_le (by change 869*(1+2^149*q)<2^31*(1+2^149*q); omega) ge))

/-- The depth-30 row for q=3 mod 8 and the depth-31 row for q=1 mod 8.
This covers one quarter of the odd cofactors at either original parent. -/
theorem parents_at_width149_quarter {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {q B : ℕ}
    (family : (B=2^30*(3+2^149*q) ∧ q%8=3) ∨ (B=2^31*(1+2^149*q) ∧ q%8=1))
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  rcases family with ⟨rfl,row⟩ | ⟨rfl,row⟩
  · exact width149 false q row hp hw below
  · exact width149 true q row hp hw below

#print axioms parents_at_width149_quarter

/-- At exact width 148, the two original parents have a common earlier odd gap-two
comparison; its lower arm lies in the ranked initial interval after ten shortcuts. -/
def width148OddBase (j : ℕ) : ℕ := 373543253+2^37*3^87*j

set_option maxRecDepth 8192 in
theorem width148_parent_iff_odd_gapTwo {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {q B j : ℕ}
    (family : (B=2^30*(3+2^148*q) ∧ j=q) ∨ (B=2^31*(1+2^148*q) ∧ j=3*q))
    (below : TriplingAgreementBelowWith W P B) :
    let z:=width148OddBase j
    z%16=5 ∧ z%27=8 ∧ 40*z<7*B ∧ (P z ↔ P 1) ∧
      ((P B ↔ P (9*B-1)) ↔ (P z ↔ P (9*z+2))) := by
  dsimp only
  have fee (n : ℕ) (hn : 0<n) (small : 869*n<B) : P n ↔ P 1 :=
    TriplingDescentWords.initial_interval hp hw below hn
      (small.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have low : shortcutStep^[10] (width148OddBase j)=1094365+2^27*3^88*j := by
    rw [show width148OddBase j=373543253+2^10*(2^27*3^87*j) by unfold width148OddBase; ring,
      shortcutIterate_add_pow,show shortcutStep^[10] 373543253=1094365 by decide,
      show shortcutSlope 10 373543253=3 by decide]; ring
  have upper : shortcutStep^[36] (9*width148OddBase j+2)=1535221933+2*3^111*j := by
    rw [show 9*width148OddBase j+2=3361889279+2^36*(2*3^89*j) by unfold width148OddBase; ring,
      shortcutIterate_add_pow,show shortcutStep^[36] 3361889279=1535221933 by decide,
      show shortcutSlope 36 3361889279=3^22 by decide]; ring
  have small : 869*(1094365+2^27*3^88*j)<B := by
    rcases family with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have paid := (iterate_label hp low).trans (fee _ (by positivity) small)
  refine ⟨by unfold width148OddBase; omega,by unfold width148OddBase; omega,?_,paid,?_⟩
  · rcases family with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold width148OddBase <;> omega
  · rcases family with ⟨hB,hj⟩ | ⟨hB,hj⟩ <;> subst B <;> subst j
    · have base := (iterate_label hp (shortcutFork_halvings 30 (3+2^148*q))).trans (fee _ (by positivity) (by omega))
      have hit : shortcutStep^[177] (9*(2^30*(3+2^148*q))-1)=1535221933+2*3^111*q := by
        rw [show 9*(2^30*(3+2^148*q))-1=28991029247+2^177*(18*q) by omega,
          shortcutIterate_add_pow,show shortcutStep^[177] 28991029247=1535221933 by decide,
          show shortcutSlope 177 28991029247=3^109 by decide]; ring
      exact iff_congr (base.trans paid.symm) ((iterate_label hp hit).trans (iterate_label hp upper).symm)
    · have base := (iterate_label hp (shortcutFork_halvings 31 (1+2^148*q))).trans (fee _ (by positivity) (by omega))
      have hit : shortcutStep^[178] (9*(2^31*(1+2^148*q))-1)=1535221933+2*3^111*(3*q) := by
        rw [show 9*(2^31*(1+2^148*q))-1=19327352831+2^178*(18*q) by omega,
          shortcutIterate_add_pow,show shortcutStep^[178] 19327352831=1535221933 by decide,
          show shortcutSlope 178 19327352831=3^110 by decide]; ring
      exact iff_congr (base.trans paid.symm) ((iterate_label hp hit).trans (iterate_label hp upper).symm)

#print axioms width148_parent_iff_odd_gapTwo
end CollatzConjecture.TriplingWidth149Quarter

import Collatz.Community.Ledger.TriplingPositiveGermComparison
import Collatz.Community.Ledger.TriplingPositiveGermOffers
import Collatz.Community.Ledger.TriplingChargedClassRank
import Mathlib.Tactic.IntervalCases

/-! The public gSafe syntax uses F times its starting form as wallet. For a
profile arm the original parent and the upper starting form are independent
affine forms on the same cofactor. This evaluator retains the public word,
fork, terminal and subdivision tests and carries the independent parent
through each subdivision. The flag admits the alternate full 152 charge. -/
namespace CollatzConjecture.ProfileBudget
open TriplingLowClockTree (NCover)
open TriplingMixedFork Affine TriplingChargedClassRank
open private follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute

def child (r m : ℕ) (x : Form) : Form := (x.1+r*x.2,m*x.2)

def fee (bl : List (ℕ×ℕ)) (raised : Bool) (W x : Form) : Bool :=
  pay bl W.1 W.2 x || (raised && small W.1 W.2 152 x)

def wordCheck (bl : List (ℕ×ℕ)) (raised : Bool) (den : ℕ) (W x : Form) (w : List ℕ) : Bool :=
  finish W.1 W.2 den (follow (fee bl raised W) x w)

def forkCheck (bl : List (ℕ×ℕ)) (raised : Bool) (den : ℕ) (W x : Form)
    (prefixWord left right : List ℕ) : Bool :=
  match follow (fee bl raised W) x prefixWord with
  | none => false
  | some z => decide (z.1%2=1 ∧ z.2%2=0) &&
      wordCheck bl raised den W ((z.1-1)/2,z.2/2) left &&
      wordCheck bl raised den W (2*z.1+1,2*z.2) right

def check (bl : List (ℕ×ℕ)) (raised : Bool) (den : ℕ) : NCover → Form → Form → Bool
  | .word w,W,x => wordCheck bl raised den W x w
  | .fork p l r,W,x => forkCheck bl raised den W x p l r
  | .two l r,W,x => check bl raised den l (child 0 2 W) (child 0 2 x) &&
      check bl raised den r (child 1 2 W) (child 1 2 x)
  | .three l m r,W,x => check bl raised den l (child 0 3 W) (child 0 3 x) &&
      check bl raised den m (child 1 3 W) (child 1 3 x) &&
      check bl raised den r (child 2 3 W) (child 2 3 x)

/-- On the proportional budget used in the public checker, with only
permitted helpers, the two complete four-constructor evaluators coincide.
(Hosted proof: the word and fork cases are closed definitionally after
rewriting `fee bl false`, so that no equation lemma of `gPlain` or `gFork`
is generated in this module.) -/
theorem check_gSafe (bl : List (ℕ×ℕ)) (F den : ℕ) (tree : NCover) (a s : ℕ) :
    check bl false den tree (F*a,F*s) (a,s)=gSafe bl F den tree a s := by
  have fixed (W : Form) : fee bl false W=pay bl W.1 W.2 := by funext x; simp [fee]
  induction tree generalizing a s with
  | word w =>
    show finish (F*a) (F*s) den (follow (fee bl false (F*a,F*s)) (a,s) w) =
      finish (F*a) (F*s) den (follow (pay bl (F*a) (F*s)) (a,s) w)
    rw [fixed]
    try rfl
  | fork p l r =>
    show forkCheck bl false den (F*a,F*s) (a,s) p l r = gFork bl a s F den p l r
    unfold forkCheck wordCheck
    rw [fixed]
    try rfl
  | two l r il ir =>
    simp only [check,gSafe,child,Nat.zero_mul,Nat.add_zero,one_mul]
    rw [←il,←ir]
    simp only [Nat.mul_add,Nat.mul_left_comm F]
  | three l m r il im ir =>
    simp only [check,gSafe,child,Nat.zero_mul,Nat.add_zero,one_mul]
    rw [←il,←im,←ir]
    simp only [Nat.mul_add,Nat.mul_left_comm F]

def onLeaf (x : Form) (a b t : ℕ) : Form := (x.1+x.2*t,x.2*(2^a*3^b))

private theorem child_two (x : Form) (a b t r : ℕ) :
    child r 2 (onLeaf x a b t)=onLeaf x (a+1) b (t+r*2^a*3^b) := by
  ext <;> simp [onLeaf,child,pow_succ] <;> ring

private theorem child_three (x : Form) (a b t r : ℕ) :
    child r 3 (onLeaf x a b t)=onLeaf x a (b+1) (t+r*2^a*3^b) := by
  ext <;> simp [onLeaf,child,pow_succ] <;> ring

def Done (bl : List (ℕ×ℕ)) (raised : Bool) (den : ℕ) (W x : Form) : Prop :=
  (∃ w, wordCheck bl raised den W x w = true) ∨ ∃ p l r, forkCheck bl raised den W x p l r = true

theorem subdivision {bl : List (ℕ×ℕ)} {raised : Bool} {den a b t : ℕ} (tree : NCover) {W x : Form}
    (pass : check bl raised den tree (onLeaf W a b t) (onLeaf x a b t)=true) :
    Partition (fun i j r => Done bl raised den (onLeaf W i j r) (onLeaf x i j r)) a b t := by
  induction tree generalizing a b t with
  | word w => exact .done (Or.inl ⟨w,pass⟩)
  | fork p l r => exact .done (Or.inr ⟨p,l,r,pass⟩)
  | two l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp pass
    apply Partition.two
    · apply il
      simpa only [child_two,Nat.zero_mul,zero_mul,add_zero] using hl
    · apply ir
      simpa only [child_two,one_mul] using hr
  | three l m r il im ir =>
    obtain ⟨hlm,hr⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨hl,hm⟩ := Bool.and_eq_true_iff.mp hlm
    apply Partition.three
    intro k hk
    interval_cases k
    · apply il; simpa only [child_three,mul_assoc] using hl
    · apply im; simpa only [child_three,mul_assoc] using hm
    · apply ir; simpa only [child_three,mul_assoc] using hr

#print axioms check_gSafe
#print axioms subdivision
end CollatzConjecture.ProfileBudget

namespace CollatzConjecture.ProfileBudget
open Function TriplingLowClockTree TriplingMixedFork Affine TriplingChargedClassRank MixedAlignment
open private stepForm follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem payment {bl : List (ℕ×ℕ)} (member : (128,0)∈bl) {flag : Bool} {W x : Form}
    (pass : fee bl flag W x=true) :
    x.1<W.1 ∧ x.2≤W.2 ∧ (x.2.gcd 128∣x.1 → 152*x.1<W.1 ∧ 152*x.2≤W.2) := by
  obtain low|high := Bool.or_eq_true_iff.mp pass
  · obtain ⟨perm,test⟩ := Bool.and_eq_true_iff.mp low
    change decide (1*x.1<W.1 ∧ 1*x.2≤W.2)=true at test
    obtain ⟨c,k⟩ := of_decide_eq_true test
    refine ⟨by simpa using c,by simpa using k,?_⟩
    intro div
    have ok := List.all_eq_true.mp perm _ member
    change decide (x.1%(x.2.gcd 128)≠0%(x.2.gcd 128))=true at ok
    have nz := of_decide_eq_true ok
    simp [Nat.mod_eq_zero_of_dvd div] at nz
  · have high := (Bool.and_eq_true_iff.mp high).2
    change decide (152*x.1<W.1 ∧ 152*x.2≤W.2)=true at high
    obtain ⟨c,k⟩ := of_decide_eq_true high
    exact ⟨by omega,by omega,fun _ => ⟨c,k⟩⟩

private theorem ordinary_step (f : Form → Bool) (x : Form) {op : ℕ}
    (ho : op<4) : stepForm f x op = move x op := by
  interval_cases op <;> rfl

private theorem split_follow {bl : List (ℕ×ℕ)} (member : (128,0)∈bl)
    {flag : Bool} {W : Form} (x : Form) (w : List ℕ) {target : Form}
    (pass : follow (fee bl flag W) x w=some target) :
    walk x w=some target ∨ ∃ word z, walk x word=some z ∧ Opportunity W z := by
  induction w generalizing x with
  | nil => exact Or.inl pass
  | cons op w ih =>
    cases hs : stepForm (fee bl flag W) x op with
    | none => simp [follow,hs] at pass
    | some y =>
      simp only [follow,hs,Option.bind_some] at pass
      by_cases ho : op<4
      · rw [ordinary_step _ _ ho] at hs
        obtain hw|⟨tail,z,hw,hz⟩ := ih y pass
        · exact Or.inl (by simp [walk,hs,hw])
        · exact Or.inr ⟨op::tail,z,by simp [walk,hs,hw],hz⟩
      right
      rcases op with _|_|_|_|_|_|op
      · omega
      · omega
      · omega
      · omega
      · simp only [stepForm] at hs
        split at hs
        next valid =>
          obtain ⟨hb,hd,hf⟩ := valid
          obtain ⟨c,k,_⟩ := payment member hf
          exact ⟨[],x,rfl,.forward hb hd c k⟩
        next => contradiction
      · simp only [stepForm] at hs
        split at hs
        next valid =>
          obtain ⟨hb,hd,hf⟩ := valid
          obtain ⟨c,k,charged⟩ := payment member hf
          exact ⟨[],x,rfl,.reverse hb hd c k charged⟩
        next => contradiction
      · simp [stepForm] at hs

private theorem word_exit {bl : List (ℕ×ℕ)} (member : (128,0)∈bl)
    {flag : Bool} {W x : Form} {w : List ℕ} (pass : wordCheck bl flag 38 W x w=true) :
    ∃ word z, walk x word=some z ∧ Opportunity W z := by
  unfold wordCheck at pass
  cases hw : follow (fee bl flag W) x w with
  | none => simp [hw,finish] at pass
  | some z =>
    obtain native|gate := split_follow member x w hw
    · simp only [hw,finish,small,Bool.and_eq_true,decide_eq_true_eq] at pass
      exact ⟨w,z,native,.interval pass.2.1 pass.2.2⟩
    · exact gate

private theorem cone_extend {q : ℤ} {s x y : State} (start : Trapped q s x) (next : Meet q x y) :
    Trapped q s y := by obtain ⟨r,h⟩ := start; exact ⟨r,h.trans next⟩

private theorem word_contact {bl : List (ℕ×ℕ)} (member : (128,0)∈bl)
    {flag : Bool} {W x : Form} {w : List ℕ} (pass : wordCheck bl flag 38 W x w=true)
    {f : Frame} (odd : f.q%2=1) {s : State} (start : Trapped f.q s (eval f x)) :
    ∃ z, Trapped f.q s (eval f z) ∧ Opportunity W z := by
  obtain ⟨word,z,hw,opp⟩ := word_exit member pass
  exact ⟨z,cone_extend start (walk_meet f odd word hw),opp⟩

theorem leaf_contact {bl : List (ℕ×ℕ)} (member : (128,0)∈bl)
    {flag : Bool} {W x : Form} (doneWord : Done bl flag 38 W x)
    {f : Frame} (odd : f.q%2=1) {s : State} (sing : s.bin=0) (start : Trapped f.q s (eval f x)) :
    ∃ z, Trapped f.q s (eval f z) ∧ Opportunity W z := by
  obtain ⟨w,ok⟩|⟨pre,l,r,pass⟩ := doneWord
  · exact word_contact member ok odd start
  unfold forkCheck at pass
  cases hp : follow (fee bl flag W) x pre with
  | none => simp [hp] at pass
  | some z =>
    obtain ⟨a,k⟩ := z
    simp only [hp,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨⟨oa,ek⟩,lo⟩,hi⟩ := pass
    obtain nat|⟨w,c,hw,opp⟩ := split_follow member x pre hp
    · have current := cone_extend start (walk_meet f odd pre nat)
      have ev : (eval f (a,k)).bin%2=0 := by
        have ai : (a:ℤ)%2=1 := by exact_mod_cast oa
        have ki : (k:ℤ)%2=0 := by exact_mod_cast ek
        change (f.q*((a:ℤ)+1)+(k:ℤ)*f.binaryNumerator)%2=0
        rw [Int.add_emod,Int.mul_emod f.q,show ((a:ℤ)+1)%2=0 by omega,Int.mul_emod (k:ℤ),ki]
        simp
      obtain left|right := fork_color odd sing ev
      · apply word_contact member lo odd
        rw [fork_lower_eval f oa ek]; exact left.mp current
      · apply word_contact member hi odd
        rw [fork_upper_eval]; exact right.mp current
    · exact ⟨c,cone_extend start (walk_meet f odd w hw),opp⟩

#print axioms leaf_contact
end CollatzConjecture.ProfileBudget

namespace CollatzConjecture.ProfileBudget
open Function TriplingLowClockTree TriplingMixedFork Affine TriplingChargedClassRank MixedAlignment

/-- No finite original-wallet upper cover can supply the 38-price endpoint
on this physical profile. Two/three subdivisions transport the original
wallet together with the upper arm. Gates may be permitted at face cost
or paid in full at their 152 charge. -/
theorem no_original_cover {P : MixedFreeProfiles.Profile}
    (mem : P∈MixedFreeProfiles.Frontier.profiles) {bl : List (ℕ×ℕ)} (bar : (128,0)∈bl)
    {N p L : ℕ} (hN : 0<N) (height : P.height=N+1) (odN : N%2=1)
    (pp : 0<p) (od : p%2=1) (den : 0<P.denominator) (num : 0<P.numerator)
    (sc : 2*p*P.numerator=L*P.denominator) (tree : NCover) (flag : Bool) :
    check bl flag 38 tree (P.parent,L) (N,2*p)=false := by
  cases h : check bl flag 38 tree (P.parent,L) (N,2*p) with
  | false => rfl
  | true =>
    exfalso
    have pass : check bl flag 38 tree (onLeaf (P.parent,L) 0 0 0) (onLeaf (N,2*p) 0 0 0)=true := by
      simpa [onLeaf] using h
    let H := (N+1)/2
    have Hval : N+1=2*H := by dsimp [H]; omega
    obtain ⟨a,b,t,doneWord,l,z,ht,sel⟩ := Upper.selected_leaf H p od (subdivision tree pass)
    let f := Upper.frame p a b l z
    let s : State := ⟨0,(N:ℚ)+1,1⟩
    have source : eval f (onLeaf (N,2*p) a b t)=s := Upper.physical_seed pp Hval ht sel
    have entered : Trapped f.q s (eval f (onLeaf (N,2*p) a b t)) := by
      rw [source]; exact ⟨0,Meet.refl _ _⟩
    obtain ⟨x,⟨r,reach⟩,opp⟩ := leaf_contact bar doneWord (Upper.frame_odd p a b l z od) (show s.bin=0 by rfl) entered
    have fq : 0<f.q := by change 0<(p:ℤ)*3^b; positivity
    have payment := offered (z:=z) pp od den num sc ht opp
    exact no_pay_meet_frontier mem (Upper.frame_odd p a b l z od) fq hN height rfl rfl rfl reach payment

/-- Substitute the actual upper and original-parent affine directions from
3^D*u=1+2^g*v into the checker, for every audited physical profile. -/
theorem physical_original_cover {g d D : ℕ} {P : MixedFreeProfiles.Profile}
    (row : ((g,d,D),P) ∈ MixedFreeProfiles.Frontier.rows)
    {bl : List (ℕ×ℕ)} (bar : (128,0)∈bl) (tree : NCover) (flag : Bool) :
    check bl flag 38 tree (P.parent,2^d*(2^(g+1)*9)) (P.height-1,2*3^(D+2))=false := by
  have audit := (MixedFreeProfiles.Frontier.physicalShadow row).1
  simp only [MixedFreeProfiles.Frontier.physical,decide_eq_true_eq] at audit
  obtain ⟨_,_,vp,vo,_,_,_,_,num,den⟩ := audit
  apply no_original_cover (P:=P) (List.mem_map_of_mem row) bar vp (by omega) vo (by positivity) _ (by rw [den]; positivity) (by rw [num]; positivity) _ tree flag
  · have pow3 (n : ℕ) : 3^n%2=1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ,Nat.mul_mod,ih]
    exact pow3 _
  · rw [num,den,pow_add,pow_add,pow_succ]; ring

/-- The mask read from the M36 record in ordinary (modulus,residue) form. -/
def m36 : List (ℕ×ℕ) := MixedFreeProfiles.Frontier.Joint.marks.map fun x => (x.1*x.2.1,x.2.2)

/-- The retained 14 classes are free at arbitrarily deep physical parents,
and none admits a finite upper-arm original-wallet certificate. -/
theorem joint_original_cover {g d D : ℕ} {P : MixedFreeProfiles.Profile}
    (row : ((g,d,D),P) ∈ MixedFreeProfiles.Frontier.rows)
    (keep : MixedFreeProfiles.Frontier.Joint.retained g d D=true) (tree : NCover) :
    (check m36 true 38 tree (P.parent,2^d*(2^(g+1)*9)) (P.height-1,2*3^(D+2))=false) ∧
    ∀ h m lo : ℕ, ∃ t u v : ℕ, lo≤t ∧ 3^m∣t ∧ 2^h∣v+1 ∧
      v=P.height-1+2*3^(D+2)*t ∧ u=P.parent/2^d+2^(g+1)*9*t ∧
      0<u ∧ u%2=1 ∧ v%2=1 ∧ (2^d*u)%9=1 ∧ 3^D*u=1+2^g*v ∧
      ∀ c ∈ m36, (2^d*u)%c.1≠c.2 := by
  refine ⟨physical_original_cover row (by decide +kernel) tree true,?_⟩
  intro h m lo
  obtain ⟨t,u,v,large,prec,deep,vdef,udef,pos,ou,ov,gate,rel,free⟩ :=
    MixedFreeProfiles.Frontier.Joint.representatives row keep h m lo
  refine ⟨t,u,v,large,prec,deep,vdef,udef,pos,ou,ov,gate,rel,?_⟩
  intro c hc
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hc
  exact free x mem

#print axioms joint_original_cover
end CollatzConjecture.ProfileBudget

/-! A simultaneous comparison of the two physical profile arms can also try
to merge the ordinary/gate words without paying an interval endpoint. This
file permits direct word meetings, interval pairs, symmetry, composition,
and the two required continuations at any project tower fork. -/
namespace CollatzConjecture.ProfileBudget
open Function TriplingMixedFork Affine MixedAlignment
open private stepForm follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute

inductive Certified (bl : List (ℕ×ℕ)) (raised : Bool) (W : Form) : Form → Form → Prop
  | word {x y : Form} (ops : List ℕ) : follow (fee bl raised W) x ops=some y → Certified bl raised W x y
  | interval {x y : Form} : finish W.1 W.2 38 (some x)=true → finish W.1 W.2 38 (some y)=true →
      Certified bl raised W x y
  | symm {x y : Form} : Certified bl raised W x y → Certified bl raised W y x
  | trans {x y z : Form} : Certified bl raised W x y → Certified bl raised W y z → Certified bl raised W x z
  | fork {a k : ℕ} {y : Form} : a%2=1 → k%2=0 →
      Certified bl raised W ((a-1)/2,k/2) y → Certified bl raised W (2*a+1,2*k) y →
      Certified bl raised W (a,k) y

/-- Two paid or ordinary project words ending at the identical affine form
constitute a direct merge, even when they have different clock lengths. -/
theorem Certified.merge {bl flag W x y z} (l r : List ℕ)
    (left : follow (fee bl flag W) x l=some z) (right : follow (fee bl flag W) y r=some z) :
    Certified bl flag W x y := .trans (.word l left) (.symm (.word r right))

private theorem both_gate {bl : List (ℕ×ℕ)} (bar : (128,0)∈bl) {flag W a k}
    (admit : a%9=1) (stride : k%9=0) (paid : fee bl flag W (a,k)=true) :
    Opportunity W (a,k) ∧ Opportunity W (9*a-1,9*k) := by
  obtain ⟨cb,ck,charged⟩ := payment bar paid
  change a<W.1 at cb
  change k≤W.2 at ck
  change k.gcd 128∣a → 152*a<W.1 ∧ 152*k≤W.2 at charged
  refine ⟨.forward admit stride cb ck,.reverse (by omega) (by omega) ?_ ?_ ?_⟩
  · simpa only [show (9*a-1+1)/9=a by omega] using cb
  · simpa using ck
  · simpa only [show (9*a-1+1)/9=a by omega,show 9*k/9=k by omega] using charged

private theorem instruction {bl : List (ℕ×ℕ)} (bar : (128,0)∈bl) {flag W} {P : MixedFreeProfiles.Profile}
    {f : Frame} (odd : f.q%2=1) (offered : ∀ x, Opportunity W x → OfferedRank P (eval f x))
    {x y : Form} (op : ℕ) (h : stepForm (fee bl flag W) x op=some y) :
    FiniteComparison f.q P (eval f x) (eval f y) := by
  obtain ⟨a,k⟩ := x
  by_cases low : op<4
  · rw [ordinary_step _ _ low] at h; exact .native (move_meet f odd h)
  rcases op with _|_|_|_|_|_|op
  · omega
  · omega
  · omega
  · omega
  · simp only [stepForm] at h
    split at h
    next valid =>
      obtain ⟨admit,stride,paid⟩ := valid
      simp only [Option.some.injEq] at h
      subst y
      obtain ⟨a,b⟩ := both_gate bar admit stride paid
      exact .offered (offered _ a) (offered _ b)
    next => contradiction
  · simp only [stepForm] at h
    split at h
    next valid =>
      obtain ⟨admit,stride,paid⟩ := valid
      simp only [Option.some.injEq] at h
      subst y
      obtain ⟨lo,hi⟩ := both_gate bar (a:=(a+1)/9) (k:=k/9) (by omega) (by omega) paid
      have ex : 9*((a+1)/9)-1=a := by omega
      have ey : 9*(k/9)=k := by omega
      rw [ex,ey] at hi
      exact .offered (offered _ hi) (offered _ lo)
    next => contradiction
  · simp [stepForm] at h

theorem certificate_specializes {bl : List (ℕ×ℕ)} (bar : (128,0)∈bl) {flag W} {P : MixedFreeProfiles.Profile}
    {f : Frame} (odd : f.q%2=1) (offered : ∀ x, Opportunity W x → OfferedRank P (eval f x))
    {x y : Form} (cert : Certified bl flag W x y) : FiniteComparison f.q P (eval f x) (eval f y) := by
  induction cert with
  | word w hw =>
    rename_i x y
    induction w generalizing x with
    | nil => simp only [follow,Option.some.injEq] at hw; subst y; exact .native (Meet.refl _ _)
    | cons op tail ih =>
      cases hs : stepForm (fee bl flag W) x op with
      | none => simp [follow,hs] at hw
      | some z =>
        simp only [follow,hs,Option.bind_some] at hw
        exact .trans (instruction bar odd offered _ hs) (ih hw)
  | interval v w =>
    simp only [finish,small,Bool.and_eq_true,decide_eq_true_eq] at v w
    exact .offered (offered _ (.interval v.2.1 v.2.2)) (offered _ (.interval w.2.1 w.2.2))
  | symm _ ih => exact .symm ih
  | trans _ _ left right => exact .trans left right
  | @fork a k y parity even _ _ lo hi =>
    rw [fork_lower_eval f parity even] at lo
    rw [fork_upper_eval] at hi
    apply FiniteComparison.fork _ lo hi
    have ai : (a:ℤ)%2=1 := by exact_mod_cast parity
    have ki : (k:ℤ)%2=0 := by exact_mod_cast even
    change (f.q*((a:ℤ)+1)+(k:ℤ)*f.binaryNumerator)%2=0
    rw [Int.add_emod,Int.mul_emod f.q,show ((a:ℤ)+1)%2=0 by omega,Int.mul_emod (k:ℤ),ki]
    simp

private theorem lower_positive {g b a h l z t D N u : ℕ}
    (Hval : N+1=2*h) (selected : h+3^(D+2)*t=2^a*z)
    (rel : 3^D*u=1+2^g*N) (ou : u%2=1) (size : 3*(2^g)≤3^D+3) :
    let f := Upper.frame (3^(D+2)) a b l z
    let x := eval f (onLeaf (u,2^(g+1)*9) a b t)
    f.q ≤ (step f.q x).bin := by
  let f := Upper.frame (3^(D+2)) a b l z
  let x := eval f (onLeaf (u,2^(g+1)*9) a b t)
  change f.q ≤ (step f.q x).bin
  have hh : (N:ℤ)+1=2*h := by exact_mod_cast Hval
  have sel : (h:ℤ)+3^(D+2)*t=2^a*z := by exact_mod_cast selected
  have base : (3:ℤ)^D*u=1+2^g*N := by exact_mod_cast rel
  have sz : 3*(2:ℤ)^g≤3^D+3 := by exact_mod_cast size
  have xb : x.bin=(3:ℤ)^b*9*(3^D+1-2^g) := by
    dsimp [x,f,Affine.eval,Upper.frame,onLeaf]
    rw [pow_add (3:ℤ) D 2] at sel ⊢
    rw [pow_succ (2:ℤ)]
    linear_combination (3:ℤ)^b*9*2*(2:ℤ)^g*sel + (3:ℤ)^b*9*base + (3:ℤ)^b*9*(2:ℤ)^g*hh
  have even : x.bin%2=0 := by
    have c1 : ((u+2^(g+1)*9*t:ℕ):ℤ)%2=1 := by
      exact_mod_cast (show (u+2^(g+1)*9*t)%2=1 by rw [pow_succ',Nat.mul_assoc,Nat.mul_assoc,Nat.add_mod,ou]; simp)
    have c2 : (((2^(g+1)*9)*(2^a*3^b):ℕ):ℤ)%2=0 := by
      exact_mod_cast (show ((2^(g+1)*9)*(2^a*3^b))%2=0 by rw [pow_succ',Nat.mul_assoc,Nat.mul_assoc]; simp)
    change (f.q*((((u+2^(g+1)*9*t:ℕ):ℤ))+1)+((((2^(g+1)*9)*(2^a*3^b):ℕ):ℤ))*f.binaryNumerator)%2=0
    rw [Int.add_emod,Int.mul_emod f.q,show ((↑(u+2^(g+1)*9*t):ℤ)+1)%2=0 by omega,Int.mul_emod _ f.binaryNumerator,c2]
    simp
  simp only [step,ite_eq_left even]
  have pre : 2*f.q ≤ 3*x.bin := by
    rw [xb]
    change 2*(((3^(D+2):ℕ):ℤ)*3^b) ≤ _
    push_cast; rw [pow_add]
    exact (by have := mul_nonneg (by positivity : 0≤(3:ℤ)^b) (sub_nonneg.mpr sz); linarith only [this])
  omega

/-- For each physical profile no finite subdivision can compare its two
arms by project words, interval pairs, and two-continuation tower forks. -/
theorem physical_no_comparison {g d D : ℕ} {P : MixedFreeProfiles.Profile}
    (row : ((g,d,D),P) ∈ MixedFreeProfiles.Frontier.rows)
    {bl : List (ℕ×ℕ)} (bar : (128,0)∈bl) (flag : Bool) :
    ¬ Partition (fun a b t => Certified bl flag
      (onLeaf (P.parent,2^d*(2^(g+1)*9)) a b t)
      (onLeaf (P.height-1,2*3^(D+2)) a b t)
      (onLeaf (P.parent/2^d,2^(g+1)*9) a b t)) 0 0 0 := by
  intro tree
  have audit := (MixedFreeProfiles.Frontier.physicalShadow row).1
  simp only [MixedFreeProfiles.Frontier.physical,decide_eq_true_eq] at audit
  obtain ⟨_,ou,hN,oddN,_,_,rel,_,num,den⟩ := audit
  let N := P.height-1
  let p := 3^(D+2)
  let H := (N+1)/2
  let L := 2^d*(2^(g+1)*9)
  have Hval : N+1=2*H := by dsimp [H,N]; omega
  have pp : 0<p := by dsimp [p]; positivity
  have po : p%2=1 := by
    have pow3 (n : ℕ) : 3^n%2=1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ,Nat.mul_mod,ih]
    exact pow3 _
  obtain ⟨a,b,t,cert,l,z,ht,sel⟩ := Upper.selected_leaf H p po tree
  let f := Upper.frame p a b l z
  let s : State := ⟨0,(N:ℚ)+1,1⟩
  have source : eval f (onLeaf (N,2*p) a b t)=s := Upper.physical_seed pp Hval ht sel
  have fq : 0<f.q := by change 0<(p:ℤ)*3^b; positivity
  have sc : 2*p*P.numerator=L*P.denominator := by
    dsimp [p,L]; rw [num,den,pow_add,pow_add,pow_succ]; ring
  have offers (x) (h : Opportunity (onLeaf (P.parent,L) a b t) x) :
      OfferedRank P (eval f x) :=
    offered pp po (by rw [den]; positivity) (by rw [num]; positivity) sc ht h
  have fail := certificate_specializes (P:=P) bar (Upper.frame_odd p a b l z po) offers cert
  change FiniteComparison f.q P (eval f (onLeaf (N,2*p) a b t)) _ at fail
  rw [source] at fail
  have size : 3*(2^g)≤3^D+3 :=
    of_decide_eq_true (List.all_eq_true.mp (show MixedFreeProfiles.Frontier.rows.all
      (fun r => decide (3*(2^r.1.1)≤3^r.1.2.2+3))=true by decide +kernel) _ row)
  have positive := lower_positive (b:=b) (l:=l) Hval sel rel ou size
  exact no_comparison_frontier (P:=P) (List.mem_map_of_mem row) (Upper.frame_odd p a b l z po) fq hN
    (by omega) rfl rfl rfl 1
    (by simpa only [Function.iterate_one] using positive) fail

private theorem map_partition {u v : ℕ → ℕ → ℕ → Prop} (convertLeaf : ∀ a b t, u a b t → v a b t)
    {i j r : ℕ} (tree : Partition u i j r) : Partition v i j r := by
  induction tree with
  | done yes => exact .done (convertLeaf _ _ _ yes)
  | two _ _ ih jh => exact .two ih jh
  | three _ ih => exact .three ih

/-- This includes the raw project merge test where two different explicit
words end at one common form. The words may vary freely across leaves. -/
theorem no_word_merge {g d D : ℕ} {P : MixedFreeProfiles.Profile}
    (row : ((g,d,D),P) ∈ MixedFreeProfiles.Frontier.rows)
    {bl : List (ℕ×ℕ)} (bar : (128,0)∈bl) (flag : Bool) :
    ¬ Partition (fun a b t =>
      let accept := fee bl flag (onLeaf (P.parent,2^d*(2^(g+1)*9)) a b t)
      ∃ (target : Form) (left right : List ℕ),
        follow accept (onLeaf (P.height-1,2*3^(D+2)) a b t) left=some target ∧
        follow accept (onLeaf (P.parent/2^d,2^(g+1)*9) a b t) right=some target) 0 0 0 := by
  intro tree
  apply physical_no_comparison row bar flag
  apply map_partition _ tree
  rintro a b t ⟨target,left,right,u,v⟩
  exact Certified.merge _ _ u v

/-- Even factor one in the public start-proportional checker gives the
upper arm a larger slope budget than the actual original parent. -/
theorem proportional_slope_exceeds {g d D F : ℕ} {P : MixedFreeProfiles.Profile}
    (row : ((g,d,D),P) ∈ MixedFreeProfiles.Frontier.rows) (pos : 0<F) :
    2^d*(2^(g+1)*9)<F*(2*3^(D+2)) := by
  have audit := (MixedFreeProfiles.Frontier.physicalShadow row).1
  simp only [MixedFreeProfiles.Frontier.physical,decide_eq_true_eq] at audit
  obtain ⟨_,_,_,_,_,_,_,_,num,den⟩ := audit
  have eq : 2*3^(D+2)*P.numerator=(2^d*(2^(g+1)*9))*P.denominator := by
    rw [num,den,pow_add,pow_add,pow_succ]; ring
  have h := Nat.mul_lt_mul_of_pos_left (MixedFreeProfiles.Frontier.numerator_lt_denominator
    (List.mem_map_of_mem row)) (by positivity : 0<2*3^(D+2))
  rw [eq] at h
  exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right h) (Nat.le_mul_of_pos_left _ pos)

#print axioms proportional_slope_exceeds
#print axioms physical_no_comparison
#print axioms no_word_merge
end CollatzConjecture.ProfileBudget

import Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
import Collatz.Community.Ledger.TriplingLowerFirstPhysicalAgreement

namespace CollatzConjecture.TriplingLowerFirstShortHeightOne
open TriplingAffineRoute
open private link buy upper terminal position from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

/- The physical cofactor is c = c₀ + 3^49 i. Height one selects i = 5 mod 16.
   On the c = 17 mod 32 arm, ten steps give N = (81c−1)/32. Its three
   nonzero classes mod 4 use the gates 4N, 3^11·2^27·v−17, (64c+2)/3.
   The c = 1 mod 32 arm uses 18c+1 and (64c+2)/3 to reach the paid 4c−1. -/
private inductive Row | joint | one | two | three | four | eight

private def indices : Row → ℕ × ℕ
  | .joint => (5,32)
  | .one => (85,128)
  | .two => (53,128)
  | .three => (21,128)
  | .four => (117,256)
  | .eight => (245,256)

private def row (x d : ℕ) (j : Row) : Form :=
  (x+d*(indices j).1, d*(indices j).2)

private def field (a plus minus div : ℕ) (f : Form) : Form :=
  ((a*f.1+plus-minus)/div,a*f.2/div)

private def co := row 174994902331467527225746 239299329230617529590083
private def vrow := row 145056255511 198359290368
private def budget := row 4032563569549994178017299 5514387815967906273951744
private def target := row 5599836874606960871223869 7657578535379760946882656
private def mate := row 699979609325870108902983 957197316922470118360332
private def site (j : Row) := field 81 0 1 32 (co j)

set_option maxRecDepth 8192 in
private theorem paid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (j : Row) (n : ℕ)
    (left : P (value (mate j) n)↔P 1)
    (below : TriplingAgreementBelowWith W P (value (budget j) n)) :
    P (value (target j) n)↔P 1 := by
  let grade (j : Row) := field (3^31) 0 1 1 (vrow j)
  let donor (j : Row) := field (2^31) 0 1 1 (vrow j)
  have earlier :=
    (link hp (grade j) (donor j) 0 31 (by cases j <;> decide +kernel) n).trans
      (terminal hp hw (budget j) (donor j) (by cases j <;> decide) n below)
  cases j with
  | joint =>
    let g := field 18 1 0 1 (co .joint)
    let h := field 64 2 0 3 (co .joint)
    exact (link hp (target .joint) (upper g) 10 6 (by decide +kernel) n).trans
      ((buy hw (budget .joint) g (by decide) n below).symm.trans
      ((link hp g (upper h) 4 9 (by decide +kernel) n).trans
      ((buy hw (budget .joint) h (by decide) n below).symm.trans
      ((link hp h (mate .joint) 10 6 (by decide +kernel) n).trans left))))
  | one =>
    let g := field 4 0 0 1 (site .one)
    exact (link hp (target .one) (site .one) 10 0 (by decide +kernel) n).trans
      ((link hp (site .one) g 0 2 (by decide +kernel) n).trans
      ((buy hw (budget .one) g (by decide) n below).trans
      ((link hp (upper g) (grade .one) 4 16 (by decide +kernel) n).trans earlier)))
  | two =>
    let g := field (3^11*2^27) 0 17 1 (vrow .two)
    exact (link hp (target .two) (site .two) 10 0 (by decide +kernel) n).trans
      ((link hp (site .two) g 1 42 (by decide +kernel) n).trans
      ((buy hw (budget .two) g (by decide) n below).trans
      ((link hp (upper g) (grade .two) 27 0 (by decide +kernel) n).trans earlier)))
  | three =>
    let g := field 64 2 0 3 (co .three)
    exact (link hp (target .three) (site .three) 10 0 (by decide +kernel) n).trans
      ((link hp (site .three) (upper g) 1 12 (by decide +kernel) n).trans
      ((buy hw (budget .three) g (by decide) n below).symm.trans
      ((link hp g (mate .three) 10 6 (by decide +kernel) n).trans left)))
  | four =>
    exact (link hp (target .four) (site .four) 10 0 (by decide +kernel) n).trans
      ((link hp (site .four) (mate .four) 3 10 (by decide +kernel) n).trans left)
  | eight =>
    let u := field 1 0 0 8 (site .eight)
    exact (link hp (target .eight) (site .eight) 10 0 (by decide +kernel) n).trans
      ((link hp (site .eight) u 3 0 (by decide +kernel) n).trans
      (terminal hp hw (budget .eight) u (by decide) n below))

private theorem partition (i : ℕ) (h : i%16=5) :
    ∃ (j : Row) (n : ℕ), i=(indices j).1+(indices j).2*n := by
  have split : i%32=5 ∨ i%128=85 ∨ i%128=53 ∨ i%128=21 ∨ i%256=117 ∨ i%256=245 := by omega
  rcases split with v|v|v|v|v|v
  · exact ⟨.joint,i/32,by change i=5+32*(i/32);omega⟩
  · exact ⟨.one,i/128,by change i=85+128*(i/128);omega⟩
  · exact ⟨.two,i/128,by change i=53+128*(i/128);omega⟩
  · exact ⟨.three,i/128,by change i=21+128*(i/128);omega⟩
  · exact ⟨.four,i/256,by change i=117+256*(i/256);omega⟩
  · exact ⟨.eight,i/256,by change i=245+256*(i/256);omega⟩

/-- The entire height-one short odd-cofactor gap at the original parent. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {k v B m w r c Z : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (hard : w+1=6*(1+4*r))
    (cofactor : 4*c=3*r+1) (gap : 9*c=4*Z+1) (height : Z%4=2)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  apply (TriplingLowerFirstPhysicalAgreement.parent_iff hp hw physical parent inner second below).mpr
  have last : r%4=1 := by clear * -cofactor;omega
  have pos := position (k:=k) (z:=r) (by linarith only [inner,second,physical,hard])
  rw [last] at pos
  change k%128=93 at pos
  let i:=k/128
  have kk : k=93+128*i := by have h:=Nat.mod_add_div k 128;rw [pos] at h;exact h.symm
  have cv : c=174994902331467527225746+239299329230617529590083*i := by
    linarith only [physical,kk,inner,second,hard,cofactor]
  have c16 : c%16=1 := by clear * -gap height;omega
  rw [cv,Nat.add_mod,Nat.mul_mod] at c16
  norm_num at c16
  have iq : i%16=5 := by clear * -c16;omega
  obtain ⟨j,n,rep⟩:=partition i iq
  have atRow (a s : ℕ) : value (row a s j) n=a+s*i := by
    dsimp only [value,row];rw [rep];ring
  have wb : value (target j) n=w := by
    rw [target,atRow];linarith only [hard,inner,second,physical,kk]
  have bb : value (budget j) n=B := by
    rw [budget,atRow];linarith only [physical,kk,parent]
  have me : value (mate j) n=4*c-1 := by
    rw [mate,atRow,cv];clear * -i;omega
  have lm := ((TriplingLowerFirstShortCofactor.residual hp hw physical parent inner second hard below).2 last).2.2.1
  rw [show (3*r+1)/4=c by clear * -cofactor;omega] at lm
  rw [←me] at lm
  rw [←bb] at below
  rw [←wb]
  exact paid hp hw j n lm below

#print axioms agreement
end CollatzConjecture.TriplingLowerFirstShortHeightOne

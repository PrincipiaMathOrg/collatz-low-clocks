import Collatz.Community.Ledger.Original54HeightOneBook
import Collatz.Community.Ledger.CommonRankNegativeCentre
import Collatz.Community.Ledger.AdjacentEighteen
namespace CollatzConjecture.Remaining729OddCofactors
open Function Original54HeightOneBook
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

def accepts (h r : ℕ) : Bool := decide (pair h h (r-1) (3*r-1) (2^h) (3*2^h))

theorem cofactor (h j w : ℕ) (pw : 0<w) (r : ℕ) (pr : 0<r) (phase : (3^j*w)%2^h=r)
    (yes : accepts h r=true) :
    shortcutStep^[j+h] (2^j*w-1)=shortcutStep^[(j+1)+h] (2^(j+1)*w-1) := by
  let Z:=(3:ℕ)^j*w
  let m:=(2:ℕ)^h
  change Z%m=r at phase
  have parts:=Nat.mod_add_div Z m
  rw [phase] at parts
  have lo : Z-1=r-1+m*(Z/m) := by omega
  have hi : 3*Z-1=3*r-1+(3*m)*(Z/m) := by
    rw [Nat.mul_assoc]
    omega
  have hit:=lift (of_decide_eq_true yes : pair h h (r-1) (3*r-1) (2^h) (3*2^h)) (Z/m)
  change shortcutStep^[h] (r-1+m*(Z/m))=shortcutStep^[h] (3*r-1+3*m*(Z/m)) at hit
  rw [←lo,←hi] at hit
  rw [Nat.add_comm j h,Nat.add_comm (j+1) h,Function.iterate_add_apply,Function.iterate_add_apply,run j w pw,run (j+1) w pw]
  have h3 : 3^(j+1)*w=3*Z := by unfold Z;rw [pow_succ];ring
  rwa [h3]

def count (h : ℕ) := ((List.range (2^(h-1))).filter (fun i=>accepts h (2*i+1))).length
theorem count12 : count 12=1090 := by decide +kernel

theorem half (j w : ℕ) (pw : 0<w) (phase : (3^j*w)%4=3) :
    shortcutStep^[j+2] (2^j*w-1)=shortcutStep^[(j+1)+2] (2^(j+1)*w-1) :=
  cofactor 2 j w pw 3 (by decide) phase (by decide +kernel)

#print axioms cofactor
#print axioms count12
#print axioms half
end CollatzConjecture.Remaining729OddCofactors
namespace CollatzConjecture.Remaining729HardBinary
open AdjacentPhaseTree MixedNamedEvenHelper
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
private def b0 : Tree := (.fork (.fork (.fork (.fork .miss (.fork .miss (.fork (.fork (.fork (.fork .miss (.fork .miss (.fork (.fork (.hit 28954951 33) .miss) .miss))) .miss) .miss) .miss))) (.fork (.fork (.fork (.fork .miss (.fork .miss (.fork (.fork (.fork .miss (.fork (.hit 696897863 33) .miss)) .miss) .miss))) .miss) .miss) (.fork (.fork .miss (.fork .miss (.fork (.fork .miss (.fork (.fork .miss (.hit 166318407 32)) (.fork .miss (.fork (.hit 32100679 33) .miss)))) .miss))) (.fork .miss (.fork (.fork .miss (.fork (.fork .miss (.hit 178901319 31)) (.fork (.fork .miss (.hit 246010183 32)) (.fork .miss (.fork .miss (.hit 111792455 33)))))) .miss))))) (.fork (.fork (.fork (.fork .miss (.fork (.fork .miss (.fork (.fork (.fork (.fork (.hit 139579719 33) .miss) .miss) (.fork .miss (.hit 273797447 32))) .miss)) .miss)) (.fork (.fork (.fork (.fork (.fork .miss (.fork (.fork (.hit 613536071 33) .miss) .miss)) .miss) .miss) .miss) (.fork .miss (.fork .miss (.fork (.fork (.fork (.fork .miss (.hit 219271495 33)) .miss) (.fork .miss (.hit 353489223 32))) (.fork .miss (.hit 17944903 31))))))) (.fork (.fork .miss (.fork .miss (.fork (.fork (.fork (.hit 137482567 31) .miss) (.fork (.fork .miss (.fork .miss (.hit 338809159 33))) (.fork (.hit 473026887 32) .miss))) (.fork (.fork .miss (.fork .miss (.fork (.hit 1043452231 33) .miss))) .miss)))) (.fork (.fork (.fork (.hit 57790791 29) .miss) (.fork (.fork (.hit 41013575 30) .miss) (.fork (.fork (.fork .miss (.fork .miss (.hit 946983239 33))) (.fork .miss (.hit 275894599 32))) (.fork (.hit 74568007 31) .miss)))) (.fork (.hit 15847751 28) .miss)))) (.fork (.fork .miss (.fork .miss (.fork (.fork .miss (.fork .miss (.fork .miss (.fork .miss (.fork (.hit 629264711 33) .miss))))) .miss))) (.fork (.fork (.fork .miss (.fork (.fork (.fork (.fork .miss (.fork .miss (.hit 136433991 33))) .miss) .miss) .miss)) .miss) (.fork (.fork (.fork (.fork (.fork (.fork .miss (.fork .miss (.hit 1054986567 33))) (.fork (.hit 115462471 32) .miss)) (.fork .miss (.hit 48353607 31))) (.fork (.hit 81908039 30) .miss)) (.fork (.fork (.fork (.fork (.hit 98685255 32) .miss) (.fork .miss (.fork (.hit 232902983 33) .miss))) .miss) .miss)) (.fork .miss (.fork (.fork (.fork (.fork .miss (.fork (.hit 828494151 33) .miss)) .miss) .miss) .miss))))))) (.fork (.fork (.fork .miss (.fork (.fork (.fork .miss (.fork (.fork (.fork (.fork (.fork (.hit 30789959 33) .miss) .miss) .miss) .miss) .miss)) .miss) .miss)) (.fork .miss (.fork (.fork (.fork (.fork (.fork (.fork .miss (.fork .miss (.fork (.hit 507892039 33) .miss))) .miss) .miss) .miss) .miss) .miss))) (.fork (.fork (.fork (.fork (.fork .miss (.fork .miss (.fork .miss (.fork (.fork (.fork (.hit 179163463 33) .miss) .miss) (.fork (.hit 44945735 32) .miss))))) (.fork .miss (.fork (.fork .miss (.fork .miss (.fork .miss (.fork .miss (.hit 3002695 33))))) .miss))) .miss) .miss) (.fork .miss (.fork (.fork (.fork (.fork (.fork .miss (.fork (.fork .miss (.hit 402510151 32)) (.fork (.fork (.hit 536727879 33) .miss) .miss))) .miss) .miss) .miss) .miss)))))
private theorem v0 : valid b0 0 262144=true := by decide +kernel
private def b1 : Tree := (.fork (.fork (.fork (.fork .miss (.fork .miss (.fork (.fork .miss (.fork (.fork .miss (.fork (.fork .miss (.fork .miss (.hit 169169223 33))) (.fork (.hit 303386951 32) .miss))) .miss)) (.fork (.fork .miss (.fork .miss (.fork .miss (.fork .miss (.fork (.hit 882200903 33) .miss))))) .miss)))) (.fork (.fork (.fork (.fork .miss (.fork .miss (.fork .miss (.fork (.fork .miss (.hit 518345031 32)) (.fork .miss (.fork .miss (.hit 384127303 33))))))) (.fork (.fork (.fork (.fork .miss (.fork (.fork .miss (.hit 23417159 33)) .miss)) .miss) .miss) .miss)) (.fork (.fork .miss (.fork (.fork (.fork (.hit 44388679 31) .miss) (.fork (.fork (.hit 245715271 32) .miss) (.fork .miss (.fork (.hit 916803911 33) .miss)))) (.fork .miss (.fork .miss (.fork (.fork (.hit 883249479 33) .miss) .miss))))) .miss)) (.fork .miss (.fork .miss (.fork .miss (.fork .miss (.fork (.fork .miss (.fork .miss (.fork .miss (.hit 453333319 33)))) .miss))))))) (.fork .miss (.fork (.fork (.fork (.fork .miss (.fork .miss (.fork .miss (.fork (.fork .miss (.fork (.hit 345854279 33) .miss)) .miss)))) .miss) .miss) .miss))) (.fork (.fork (.fork .miss (.fork (.fork (.fork .miss (.fork .miss (.fork (.fork (.fork .miss (.fork (.hit 422662471 33) .miss)) .miss) .miss))) .miss) .miss)) .miss) .miss))
private theorem v1 : valid b1 32768 262144=true := by decide +kernel
private def b2 : Tree := (.fork (.fork (.fork .miss (.fork (.fork .miss (.fork .miss (.fork .miss (.fork .miss (.fork .miss (.fork (.fork .miss (.fork (.hit 25219399 33) .miss)) .miss)))))) (.fork .miss (.fork (.fork (.fork .miss (.fork (.fork (.fork .miss (.fork (.hit 702599495 33) .miss)) (.fork .miss (.hit 31510855 32))) .miss)) .miss) (.fork (.fork (.fork (.fork .miss (.fork (.fork (.hit 526438727 33) .miss) .miss)) .miss) .miss) .miss))))) (.fork (.fork (.fork (.fork .miss (.fork (.fork (.fork .miss (.fork .miss (.fork (.fork (.hit 554225991 33) .miss) .miss))) .miss) .miss)) .miss) .miss) .miss)) .miss)
private theorem v2 : valid b2 65536 262144=true := by decide +kernel
private def b3 : Tree := (.fork (.fork .miss (.fork .miss (.fork (.fork .miss (.fork (.fork (.fork .miss (.fork .miss (.fork (.fork (.hit 236212551 32) .miss) (.fork (.fork .miss (.hit 638865735 33)) .miss)))) .miss) (.fork .miss (.fork .miss (.fork .miss (.fork (.fork .miss (.fork (.hit 278155591 33) .miss)) .miss)))))) .miss))) (.fork (.fork (.fork (.fork .miss (.fork (.fork (.fork .miss (.fork (.fork .miss (.fork (.fork .miss (.hit 331895111 33)) .miss)) .miss)) .miss) (.fork .miss (.fork .miss (.fork (.fork (.fork .miss (.fork .miss (.hit 508055879 33))) (.fork .miss (.hit 373838151 32))) .miss))))) (.fork (.fork (.fork .miss (.fork (.fork (.fork .miss (.fork .miss (.fork .miss (.hit 904417607 33)))) .miss) .miss)) .miss) .miss)) (.fork (.fork (.fork (.fork (.fork .miss (.fork (.fork (.fork .miss (.hit 158880071 32)) (.fork (.fork .miss (.hit 293097799 33)) .miss)) .miss)) .miss) .miss) (.fork (.fork (.fork .miss (.fork .miss (.fork (.fork (.fork (.hit 54022471 33) .miss) .miss) .miss))) (.fork (.fork .miss (.hit 70799687 30)) (.fork (.fork (.fork (.fork .miss (.hit 1043878215 33)) .miss) (.fork .miss (.hit 104354119 32))) (.fork .miss (.hit 37245255 31))))) (.fork .miss (.fork .miss (.fork (.fork (.fork (.fork (.hit 968380743 33) .miss) .miss) .miss) .miss))))) (.fork .miss (.fork (.fork .miss (.fork (.fork (.fork (.fork .miss (.fork (.hit 924340551 33) .miss)) (.fork (.hit 521687367 32) .miss)) (.fork .miss (.hit 186143047 31))) .miss)) (.fork .miss (.fork (.fork .miss (.fork (.fork .miss (.fork .miss (.hit 244863303 33))) .miss)) .miss)))))) (.fork .miss (.fork .miss (.fork (.fork (.fork .miss (.fork (.fork (.fork (.fork (.fork (.hit 789598535 33) .miss) .miss) .miss) .miss) .miss)) .miss) (.fork (.fork .miss (.fork .miss (.fork .miss (.fork (.fork (.fork .miss (.hit 114315591 33)) .miss) (.fork (.hit 516968775 32) .miss))))) (.fork .miss (.fork (.fork .miss (.fork .miss (.fork .miss (.fork (.hit 1011896647 33) .miss)))) .miss))))))))
private theorem v3 : valid b3 98304 262144=true := by decide +kernel
private def b4 : Tree := (.fork (.fork (.fork .miss (.fork (.fork (.fork (.fork .miss (.fork (.fork .miss (.fork .miss (.fork .miss (.fork (.hit 888656199 33) .miss)))) .miss)) .miss) .miss) .miss)) (.fork .miss (.fork .miss (.fork .miss (.fork .miss (.fork (.fork (.fork (.fork (.hit 265277767 31) .miss) (.fork (.fork .miss (.hit 466604359 32)) (.fork (.fork .miss (.hit 600822087 33)) .miss))) (.fork .miss (.fork .miss (.fork .miss (.fork (.hit 567267655 33) .miss))))) .miss)))))) (.fork (.fork (.fork (.fork (.fork (.fork .miss (.fork .miss (.fork (.fork (.fork (.fork .miss (.hit 509858119 33)) .miss) (.fork (.hit 375640391 32) .miss)) .miss))) .miss) .miss) .miss) (.fork (.fork (.fork (.fork .miss (.fork .miss (.fork (.fork (.fork .miss (.fork .miss (.hit 970182983 33))) .miss) .miss))) .miss) .miss) .miss)) .miss))
private theorem v4 : valid b4 131072 262144=true := by decide +kernel
private def b5 : Tree := (.fork (.fork .miss (.fork .miss (.fork (.fork (.fork (.fork .miss (.fork (.fork (.fork .miss (.fork (.fork .miss (.hit 403394887 33)) .miss)) .miss) .miss)) (.fork .miss (.fork (.fork (.fork (.fork .miss (.fork (.hit 193679687 33) .miss)) .miss) .miss) (.fork (.fork (.hit 160125255 31) .miss) (.fork (.fork .miss (.hit 361451847 32)) (.fork (.fork (.hit 495669575 33) .miss) .miss)))))) (.fork (.fork (.fork .miss (.fork (.fork (.fork .miss (.hit 348868935 32)) (.fork (.fork (.hit 483086663 33) .miss) .miss)) .miss)) .miss) .miss)) .miss))) (.fork (.fork (.fork (.fork (.fork (.fork .miss (.fork .miss (.fork .miss (.fork (.fork (.hit 331305287 32) .miss) (.fork (.fork (.hit 197087559 33) .miss) .miss))))) (.fork (.fork .miss (.fork (.fork (.fork .miss (.fork .miss (.hit 742347079 33))) .miss) .miss)) .miss)) .miss) .miss) (.fork (.fork (.fork .miss (.fork (.fork .miss (.fork .miss (.fork (.fork .miss (.hit 330256711 32)) (.fork .miss (.fork (.hit 196038983 33) .miss))))) .miss)) .miss) .miss)) .miss))
private theorem v5 : valid b5 163840 262144=true := by decide +kernel
private def b6 : Tree := .miss
private theorem v6 : valid b6 196608 262144=true := by decide +kernel
private def b7 : Tree := (.fork .miss (.fork (.fork (.fork (.fork .miss (.fork (.fork .miss (.fork (.fork (.fork .miss (.fork .miss (.fork .miss (.hit 842420551 33)))) .miss) (.fork (.fork .miss (.hit 3559751 31)) (.fork (.fork (.fork (.hit 875974983 33) .miss) .miss) (.fork (.hit 204886343 32) .miss))))) .miss)) .miss) .miss) .miss))
private theorem v7 : valid b7 229376 262144=true := by decide +kernel
def chart : Tree := (.fork (.fork (.fork b0 b4) (.fork b2 b6)) (.fork (.fork b1 b5) (.fork b3 b7)))
theorem verified : valid chart 0 32768=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨v0,v4⟩),(Bool.and_eq_true_iff.mpr ⟨v2,v6⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨v1,v5⟩),(Bool.and_eq_true_iff.mpr ⟨v3,v7⟩)⟩)⟩)

def book := codes 15 chart
theorem count : book.toFinset.card=231 := by
  unfold book
  rw [List.toFinset_card_of_nodup (unique 15 chart),code_length]
  decide +kernel

theorem literal {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ) (h : t%32768 ∈ book) :
    P (2^(a (9*(32768*t))-4)-1) ↔ P (2^(a (9*(32768*t))-3)-1) :=
  closes inv chart (32768*t) 0 32768 t verified (by omega) (by decide) (sound 15 chart t h)

theorem old_book_missed (t : ℕ) : (32768*t)%32768 ∉ AdjacentEighteen.book := by
  rw [Nat.mul_mod_right]
  decide +kernel

#print axioms count
#print axioms literal
end CollatzConjecture.Remaining729HardBinary

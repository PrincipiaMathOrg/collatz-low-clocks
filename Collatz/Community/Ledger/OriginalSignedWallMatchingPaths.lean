import Collatz.Community.Ledger.OriginalSignedWallMatching

/-! # From signed entrances and the price criterion to ordinary orbit equalities

A signed entrance at −p/3^s is certified by the actual shortcut value and
slope at the least representative of its dyadic address. These two facts
fix the complete affine word, including its value at the rational center.
The finite binary depth then determines how long the certificate can be
used on an actual pair of positive integers. -/
namespace CollatzConjecture.OriginalSignedWallMatchingPaths

open Function OriginalSignedWallMatching OriginalSinglePairReduction
open private prime_coordinates from Collatz.Community.Ledger.OriginalSignedWallMatching
local notation "T" => shortcutStep

/-- A single finite parity address witnesses the signed ordinate and odd
count of its word. The denominator is odd, so the address is unique. -/
structure Seed (s p z t o : ℕ) where
  origin : ℕ
  small : origin<2^t
  mass : ℕ
  address : 3^s*origin+p=2^t*mass
  ordinate : 3^s*(T^[t] origin+z)=3^o*mass
  slope : shortcutSlope t origin=3^o

/-- The ordinary value at every lift of a signed address. -/
def Replay (s p z t o : ℕ) : Prop :=
  ∀ x M, 3^s*x+p=2^t*M → 3^s*(T^[t] x+z)=3^o*M

theorem Seed.replay {s p z t o : ℕ} (h : Seed s p z t o) : Replay s p z t o := by
  intro x M mass
  have a : 3^s*x+p ≡ 0 [MOD 2^t] := Nat.modEq_zero_iff_dvd.mpr ⟨M,mass⟩
  have b : 3^s*h.origin+p ≡ 0 [MOD 2^t] := Nat.modEq_zero_iff_dvd.mpr ⟨h.mass,h.address⟩
  have phase := Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 3).pow t s)
    (Nat.ModEq.add_right_cancel' p (a.trans b.symm))
  have xr : x%2^t=h.origin := by change x%2^t=h.origin%2^t at phase; rwa [Nat.mod_eq_of_lt h.small] at phase
  let k:=x/2^t
  have decomp : x=h.origin+2^t*k := by rw [←xr];exact (Nat.mod_add_div _ _).symm
  have eqn : 2^t*M=2^t*(h.mass+3^s*k) := calc
    _ = 3^s*x+p := mass.symm
    _ = (3^s*h.origin+p)+2^t*(3^s*k) := by rw [decomp];ring
    _ = _ := by rw [h.address];ring
  have Mval:=Nat.eq_of_mul_eq_mul_left (by positivity) eqn
  rw [decomp,shortcutIterate_add_pow,h.slope,Mval]
  calc 3^s*(T^[t] h.origin+3^o*k+z)=3^s*(T^[t] h.origin+z)+3^o*(3^s*k) := by ring
       _ = _ := by rw [h.ordinate];ring

/-- A signed arrival can be followed by an ordinary integer-center word.
Every additional clock consumes one further dyadic digit. -/
theorem Replay.post {s p z z' i j a b : ℕ} (first : Replay s p z i a)
    (later : Replay 0 z z' j b) : Replay s p z' (i+j) (a+b) := by
  intro x M shape
  have e:=first x (2^j*M) (by simpa only [pow_add,Nat.mul_assoc] using shape)
  have eq : 3^s*(T^[i] x+z)=2^j*(3^a*M) := e.trans (by ring)
  have div : 2^j∣T^[i] x+z :=
    ((by decide : Nat.Coprime 2 3).pow j s).dvd_of_dvd_mul_left ⟨_,eq⟩
  obtain ⟨m,em⟩:=div
  have mval : 3^s*m=3^a*M := Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^j) (calc
    _ = 3^s*(T^[i] x+z) := by rw [em];ring
    _ = _ := eq)
  have finish:=later (T^[i] x) m (by simpa using em)
  simp only [pow_zero,one_mul] at finish
  rw [Nat.add_comm i j,iterate_add_apply,finish,pow_add]
  calc 3^s*(3^b*m)=3^b*(3^s*m) := by ring
       _ = _ := by rw [mval];ring

theorem Replay.cycles {z i a : ℕ} (lap : Replay 0 z z i a) (k : ℕ) :
    Replay 0 z z (i*k) (a*k) := by
  induction k with
  | zero => intro x m e;simpa using e
  | succ k ih => simpa only [Nat.mul_succ] using ih.post lap

private theorem lapOne : Replay 0 1 1 1 1 :=
  (show Seed 0 1 1 1 1 from ⟨1,by decide,1,by decide,by decide +kernel,by decide +kernel⟩).replay

private theorem lapSeventeen : Replay 0 17 17 11 7 :=
  (show Seed 0 17 17 11 7 from ⟨2031,by decide,1,by decide,by decide +kernel,by decide +kernel⟩).replay

private theorem wallLow : Replay 0 6 1 4 1 :=
  (show Seed 0 6 1 4 1 from ⟨10,by decide,1,by decide,by decide +kernel,by decide +kernel⟩).replay

private theorem wallHigh : Replay 0 55 17 8 4 :=
  (show Seed 0 55 17 8 4 from ⟨201,by decide,1,by decide,by decide +kernel,by decide +kernel⟩).replay

def arm (hi : Bool) (C : ℕ) := if hi then 9*C-1 else C
def center (hi : Bool) (s p : ℕ) := if hi then 9*p+3^s else p
private def extra (hi : Bool) : ℕ := if hi then 2 else 0

private theorem arm_mass {C w D s p : ℕ} (cp : 0<C) (mass : 3^s*C+p=2^D*w) (hi : Bool) :
    3^s*arm hi C+center hi s p=2^D*(3^(extra hi)*w) := by
  cases hi
  · simpa [arm,center,extra] using mass
  · simp only [arm,center,extra,ite_true]
    have up : 9*C-1+1=9*C := by omega
    calc 3^s*(9*C-1)+(9*p+3^s)=3^s*(9*C-1+1)+9*p := by ring
         _ = 9*(3^s*C+p) := by rw [up];ring
         _ = _ := by rw [mass];ring

private theorem position {s p z i o x d w a : ℕ} (run : Replay s p z i o)
    (size : i≤d) (mass : 3^s*x+p=2^d*(3^a*w)) :
    3^s*(T^[i] x+z)=(2^(d-i)*3^(o+a))*w := by
  have pow : 2^d=2^i*2^(d-i) := by rw [←pow_add,Nat.add_sub_of_le size]
  have first:=run x (2^(d-i)*(3^a*w)) (by simpa only [pow,Nat.mul_assoc] using mass)
  rw [first,pow_add];ring

private theorem leg {s p q z i j a b x y d D w o v : ℕ} (wp : 0<w)
    (left : Replay 0 p z i o) (right : Replay s q z j v)
    (hi : i≤d) (hj : j≤D)
    (mx : 3^0*x+p=2^d*(3^a*w)) (my : 3^s*y+q=2^D*(3^b*w)) :
    T^[i] x=T^[j] y ↔ ((D:ℤ)-d=(j:ℤ)-i ∧ v+b=s+o+a) := by
  have l:=position left hi mx
  have r:=position right hj my
  simp only [pow_zero,one_mul] at l
  have l' : 3^s*(T^[i] x+z)=(2^(d-i)*3^(s+o+a))*w := by rw [l,pow_add,pow_add];ring
  have eqn : T^[i] x=T^[j] y ↔ 2^(D-j)*3^(v+b)=2^(d-i)*3^(s+o+a) := by
    constructor
    · intro e
      apply Nat.eq_of_mul_eq_mul_right wp
      rw [←r,←l',e]
    · intro e
      have h:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<(3:ℕ)^s) (r.trans (e ▸ l').symm)
      omega
  rw [eqn,prime_coordinates];omega

/-- In the actual dyadic windows the ordinary equalities hold if and only
if the proposed signed words and laps pass the arithmetic test. -/
theorem ordinary_iff {B C w p s d D : ℕ} {e : Entrances} {rev : Bool} {l : Laps}
    (bp : 0<B) (cp : 0<C) (wp : 0<w)
    (original : B+6=2^d*w) (candidate : 3^s*C+p=2^D*w)
    (low : Replay s (center rev s p) 1 e.lowTime e.lowOdd)
    (high : Replay s (center (!rev) s p) 17 e.highTime e.highOdd)
    (room : Within e l d D) :
    (T^[4+l.parentLow] B=T^[e.lowTime+l.childLow] (arm rev C) ∧
    T^[8+11*l.parentHigh] (9*B-1)=T^[e.highTime+11*l.childHigh] (arm (!rev) C)) ↔
    Matches e s rev ((D:ℤ)-d) l := by
  obtain ⟨pl,ph,cl,ch⟩:=room
  have a:=wallLow.post (lapOne.cycles l.parentLow)
  have b:=low.post (lapOne.cycles l.childLow)
  simp only [one_mul] at a b
  have c:=wallHigh.post (lapSeventeen.cycles l.parentHigh)
  have f:=high.post (lapSeventeen.cycles l.childHigh)
  have origL : 3^0*B+6=2^d*(3^0*w) := by simpa using original
  have origH : 3^0*(9*B-1)+55=2^d*(3^2*w) := by
    simp only [pow_zero,one_mul]
    rw [show 9*B-1+55=9*(B+6) by omega,original];ring
  rw [leg wp a b pl cl origL (arm_mass cp candidate rev),
    leg wp c f ph ch origH (arm_mass cp candidate (!rev))]
  unfold Matches extra side
  cases rev <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- Existence of any ordinary matches on the two prescribed signed cycles
inside the available depths is decided by the single defect and the least
possible four arrival clocks. -/
theorem ordinary_exists {B C w p s d D : ℕ} {e : Entrances} {rev : Bool}
    (bp : 0<B) (cp : 0<C) (wp : 0<w)
    (original : B+6=2^d*w) (candidate : 3^s*C+p=2^D*w)
    (low : Replay s (center rev s p) 1 e.lowTime e.lowOdd)
    (high : Replay s (center (!rev) s p) 17 e.highTime e.highOdd) :
    (∃ l, Within e l d D ∧ T^[4+l.parentLow] B=T^[e.lowTime+l.childLow] (arm rev C) ∧
      T^[8+11*l.parentHigh] (9*B-1)=T^[e.highTime+11*l.childHigh] (arm (!rev) C)) ↔
    compatible e s rev ∧ (D:ℤ)-d=binaryShift e s rev ∧ Within e (padding e s rev 0 0) d D := by
  rw [←within_iff]
  constructor
  · rintro ⟨l,room,e1,e2⟩
    exact ⟨l,(ordinary_iff bp cp wp original candidate low high room).mp ⟨e1,e2⟩,room⟩
  · rintro ⟨l,mat,room⟩
    exact ⟨l,room,(ordinary_iff bp cp wp original candidate low high room).mpr mat⟩

theorem coupled_of_test {B C w p s d D : ℕ} {e : Entrances} {rev : Bool}
    (bp : 0<B) (cp : 0<C) (wp : 0<w)
    (original : B+6=2^d*w) (candidate : 3^s*C+p=2^D*w)
    (low : Replay s (center rev s p) 1 e.lowTime e.lowOdd)
    (high : Replay s (center (!rev) s p) 17 e.highTime e.highOdd)
    (ok : compatible e s rev) (shift : (D:ℤ)-d=binaryShift e s rev)
    (room : Within e (padding e s rev 0 0) d D) : Coupled B C := by
  obtain ⟨l,_,lo,hi⟩:=(ordinary_exists bp cp wp original candidate low high).mpr ⟨ok,shift,room⟩
  cases rev
  · exact Or.inl ⟨⟨_,_,lo⟩,⟨_,_,hi⟩⟩
  · exact Or.inr ⟨⟨_,_,lo⟩,⟨_,_,hi⟩⟩

/-- The four entrances of the previously certified children themselves
satisfy the signed certificate, independently of their final equalities. -/
theorem known_entrances :
    Replay 21 (9*90553449386+3^21) 1 36 19 ∧ Replay 21 90553449386 17 41 27 ∧
    Replay 24 (9*3009986450758+3^24) 1 41 22 ∧ Replay 24 3009986450758 17 90 58 := by
  refine ⟨(show Seed 21 _ 1 36 19 from ⟨56413046753,by decide,8587090926,
    by decide +kernel,by decide +kernel,by decide +kernel⟩).replay,
    (show Seed 21 _ 17 41 27 from ⟨1518096604498,by decide,7221309115,
    by decide +kernel,by decide +kernel,by decide +kernel⟩).replay,
    (show Seed 24 _ 1 41 22 from ⟨1035212947401,by decide,132956626167,
    by decide +kernel,by decide +kernel,by decide +kernel⟩).replay,
    (show Seed 24 _ 17 90 58 from ⟨812418148190964995082682362,by decide,185348945620,
    by decide +kernel,by decide +kernel,by decide +kernel⟩).replay⟩

/-- Any cheaper candidate meeting the signed price test and the initial
ternary congruence gives a single smaller admitted original comparison on
cofinally many genuine signed-wall parents. Separate nonnegative initial
depths permit a binary price shift of either sign. -/
theorem cofinal_child {p s m₀ D₀ : ℕ} {e : Entrances} {rev : Bool}
    (low : Replay s (center rev s p) 1 e.lowTime e.lowOdd)
    (high : Replay s (center (!rev) s p) 17 e.highTime e.highOdd)
    (ok : compatible e s rev) (shift : (D₀:ℤ)-(244+486*(m₀:ℤ))=binaryShift e s rev)
    (cheaper : 2^D₀<3^s*2^(244+486*m₀))
    (coarse : 2^D₀ ≡ p+3^s [MOD 3^(min (s+2) 6)]) (bound : ℕ) :
    ∃ k>bound, ∃ B C, B+6=2^(244+486*(m₀+k)) ∧ 3^s*C+p=2^(D₀+486*k) ∧
      0<C ∧ C%9=1 ∧ C<B ∧ TriplingMersenneSupport.S B ∧
      OriginalReturnClockBarrier.Barrier B (244+486*(m₀+k)) ∧ Coupled B C := by
  let l:=padding e s rev 0 0
  let cost:=4+l.parentLow+8+11*l.parentHigh+e.lowTime+l.childLow+e.highTime+11*l.childHigh
  obtain ⟨k,far,hit⟩:=(exponent_refinement D₀ (p+3^s) (s+2)).mpr coarse (bound+p+7*3^s+cost+8)
  let d:=244+486*(m₀+k)
  let D:=D₀+486*k
  let B:=2^d-6
  have pad : k<2^(486*k) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
  have lowD : 2^(486*k)≤2^D := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by dsimp only [D];omega)
  have lowd : 2^(486*k)≤2^d := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by dsimp only [d];omega)
  have form : B+6=2^d := by dsimp only [B];omega
  have bp : 0<B := by omega
  have expMod : 3^s*9=3^(s+2) := by rw [pow_add];rfl
  have reach : 2^D ≡ p+3^s*1 [MOD 3^s*9] := by simpa only [Nat.mul_one,expMod] using hit
  obtain ⟨C,ad,eqn⟩:=(incidence_iff (Q:=3^s) (p:=p) (x:=2^D) (r:=1) (m:=9)
    (by decide) (by rw [Nat.mul_one];omega)).mpr reach
  have cp : 0<C := by omega
  have gain : 2^D+2^(486*k)≤3^s*2^d := calc
    _ = (2^D₀+1)*2^(486*k) := by dsimp only [D];rw [pow_add];ring
    _ ≤ (3^s*2^(244+486*m₀))*2^(486*k) := Nat.mul_le_mul_right _ cheaper
    _ = _ := by dsimp only [d];rw [show 244+486*(m₀+k)=(244+486*m₀)+486*k by omega,pow_add (2:ℕ) (244+486*m₀) (486*k)];ring
  have less : C<B := by
    have eB : 3^s*2^d=3^s*B+6*3^s := by rw [←form];ring
    rw [eB] at gain
    apply Nat.lt_of_mul_lt_mul_left (a:=3^s)
    omega
  have room : Within e l d D := by
    unfold Within;dsimp only [cost] at far;dsimp only [d,D];omega
  have coupled:=coupled_of_test bp cp (w:=1) (by decide)
    (by simpa only [Nat.mul_one] using form) (by simpa only [Nat.mul_one] using eqn) low high ok
    (by dsimp only [D,d];omega) room
  obtain ⟨t,_,raw,sp,clock,bar⟩:=SparseReturnClockBarrier.progression (m₀+k)
  change TriplingOneFamilySparseRequests.parent SparseReturnClockBarrier.row t+6=2^d at raw
  have old : TriplingOneFamilySparseRequests.parent SparseReturnClockBarrier.row t=B := by omega
  rw [clock] at bar
  exact ⟨k,by omega,B,C,form,eqn,cp,ad,less,old ▸ sp,old ▸ bar,coupled⟩

#print axioms known_entrances
#print axioms cofinal_child

#print axioms Seed.replay
#print axioms ordinary_iff
#print axioms ordinary_exists
end CollatzConjecture.OriginalSignedWallMatchingPaths

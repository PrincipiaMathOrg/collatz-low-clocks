import Collatz.Community.Ledger.SignedPacket

/-!
# A prescribed crossing of adjacent tripling comparisons

The first swap holds on x = 38 modulo 8192. It reduces to comparing
two progressions of common origin 11 and relative slope 256/243.
On a subprogression, this swap and a second one between neighboring
odd numbers are exactly the two signed powers. A nonconstant invariant
requires both orders of the two simultaneous swaps on every high scale.
-/
namespace CollatzConjecture.SignedPower.AdjacentSwap
open Packet
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {t u v n K x y z a b : ℕ}

def Swap (P : ℕ → Prop) (x y : ℕ) :=
  (P x ↔ P (3*y)) ∧ (P y ↔ P (3*x))

def Flip (P : ℕ → Prop) (x y : ℕ) :=
  ¬P x ∧ P (3*x) ∧ P y ∧ ¬P (3*y)

def x0 (z : ℕ) := 38+8192*z

theorem swap (i : Inv P) (z : ℕ) : Swap P (x0 z) (x0 z+1) := by
  unfold Swap x0
  rw [show 38+8192*z+1=39+8192*z by omega,
      show 3*(39+8192*z)=117+24576*z by omega,show 3*(38+8192*z)=114+24576*z by omega]
  exact ⟨contact (f:=⟨38,8192⟩) (g:=⟨117,24576⟩) (a:=3) (b:=3) i (by decide +kernel) z,
    contact (f:=⟨39,8192⟩) (g:=⟨114,24576⟩) (a:=13) (b:=13) i (by decide +kernel) z⟩

theorem at_eleven (i : Inv P) (z : ℕ) :
    (P (x0 z) ↔ P (11+2304*z)) ∧ (P (x0 z+1) ↔ P (11+2187*z)) := by
  unfold x0
  rw [show 38+8192*z+1=39+8192*z by omega]
  exact ⟨contact (f:=⟨38,8192⟩) (g:=⟨11,2304⟩) (a:=5) (b:=0) i (by decide +kernel) z,
    contact (f:=⟨39,8192⟩) (g:=⟨11,2187⟩) (a:=13) (b:=0) i (by decide +kernel) z⟩

theorem flip_iff (s : Swap P x y) : Flip P x y ↔ ¬P x ∧ P y :=
  ⟨fun h => ⟨h.1,h.2.2.1⟩,fun h => ⟨h.1,s.2.mp h.2,h.2,fun w => h.1 (s.1.mpr w)⟩⟩

theorem offset (i : Inv P) (z : ℕ) :
    Flip P (x0 z) (x0 z+1) ↔ ¬P (11+2304*z) ∧ P (11+2187*z) := by
  rw [flip_iff (swap i z),(at_eleven i z).1,(at_eleven i z).2]

def X (t : ℕ) := x0 (248832*t)
def Y (t : ℕ) := 3885+2^38*t

theorem paired (i : Inv P) (o : t%2=1) :
    (P (X t) ↔ P (3^14*t)) ∧ (P (X t+1) ↔ P (3^15*t)) := by
  unfold X x0
  rw [←Nat.mul_assoc,show 38+8192*248832*t+1=39+8192*248832*t by omega]
  exact ⟨(contact (f:=⟨38,8192*248832⟩) (g:=⟨1,3^15⟩)
    (a:=23) (b:=0) i (by decide +kernel) t).trans (pair_iff i o 14).symm,
    (contact (f:=⟨39,8192*248832⟩) (g:=⟨1,3^16⟩)
      (a:=23) (b:=0) i (by decide +kernel) t).trans (pair_iff i o 15).symm⟩

theorem odd_pair (i : Inv P) (o : t%2=1) :
    (P (Y t) ↔ P (3^14*t)) ∧ (P (Y t+2) ↔ P (3^15*t)) := by
  unfold Y
  rw [show 3885+2^38*t+2=3887+2^38*t by omega]
  exact ⟨(contact (f:=⟨3885,2^38⟩) (g:=⟨1,3^15⟩)
    (a:=38) (b:=0) i (by decide +kernel) t).trans (pair_iff i o 14).symm,
    (contact (f:=⟨3887,2^38⟩) (g:=⟨1,3^16⟩)
      (a:=38) (b:=0) i (by decide +kernel) t).trans (pair_iff i o 15).symm⟩

theorem odd_swap (i : Inv P) (t : ℕ) : Swap P (Y t) (Y t+2) := by
  unfold Swap Y
  rw [show 3885+2^38*t+2=3887+2^38*t by omega,Nat.mul_add,Nat.mul_add,
      ←Nat.mul_assoc 3 (2^38)]
  exact ⟨contact (f:=⟨3885,2^38⟩) (g:=⟨3*3887,3*2^38⟩) (a:=38) (b:=38)
      i (by decide +kernel) t,
    contact (f:=⟨3887,2^38⟩) (g:=⟨3*3885,3*2^38⟩) (a:=38) (b:=38)
      i (by decide +kernel) t⟩

def Together (P : ℕ → Prop) (t : ℕ) :=
  Flip P (X t) (X t+1) ∧ Flip P (Y t) (Y t+2)

theorem together (i : Inv P) (o : t%2=1) :
    Together P t ↔ ¬P (3^14*t) ∧ P (3^15*t) := by
  unfold Together X
  rw [flip_iff (swap i _),flip_iff (odd_swap i _)]
  change (¬P (X t) ∧ P (X t+1)) ∧ _ ↔ _
  rw [(paired i o).1,(paired i o).2,(odd_pair i o).1,(odd_pair i o).2]
  exact and_self_iff

/- Both orders occur on each sufficiently high scale if the labels
on positive integers are not constant. -/
def width (K : ℕ) := K*(6*(K+2))

theorem size (p : 0< n) (l : K*n+2≤ t+1) (r : t+1≤6*(K*n+2))
    (h : NearBy K t u) : n≤ u ∧ u≤ width K*n := by
  constructor
  · by_contra! b
    have m:=(lower_size h).trans (Nat.mul_le_mul_left K (show u+1≤ n by omega))
    omega
  have e : t+1≤6*(K+2)*n := by
    rw [Nat.mul_assoc,Nat.add_mul]
    omega
  rw [width,Nat.mul_assoc]
  exact (lower_size (invert h)).trans (Nat.mul_le_mul_left K e)

def Seen (D n : ℕ) (P : ℕ → Prop) :=
  ∃ t, n≤ t ∧ t≤ D*n ∧ t%2=1 ∧ Together P t

theorem repeated (j : Local K) (k : 0< K) (i : Inv P)
    (m : x%3≠0) (b : ¬(P x ↔ P 1)) (l : x≤ n) :
    Seen (width K) n P ∧ Seen (width K) n (fun y => ¬P y) := by
  have p : 0< n := by omega
  have h:=Nat.le_mul_of_pos_left n k
  obtain ⟨t,v,w,s,r,f,g,_,o,e,q,d,c,y⟩:=
    remote_pair j i m b (n:=K*n+2) (by omega) (by omega)
  obtain ⟨v1,v2⟩:=size p s r f
  obtain ⟨w1,w2⟩:=size p s r g
  exact ⟨⟨v,v1,v2,o,(together i o).mpr ⟨d,q⟩⟩,
    ⟨w,w1,w2,e,(together (inv_neg i) e).mpr ⟨fun z => z c,y⟩⟩⟩

theorem bad_unit (h : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ x : ℕ, x%3≠0 ∧ ¬(Reach x ↔ Reach 1) := by
  by_contra! no
  apply h
  apply open_steps_of_collatz
  apply adjacent_descent invariant ⟨0,rfl⟩
  intro t
  exact (no (1+3*t) (by omega)).trans (no (2+3*t) (by omega)).symm

def Quiet (D : ℕ) :=
  ∀ L : ℕ, ∃ n, L≤ n ∧ (¬Seen D n Reach ∨ ¬Seen D n (fun y => ¬Reach y))

theorem scale (j : Local K) (k : 0< K) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Quiet (width K) := by
  constructor
  · intro h L
    refine ⟨L,le_rfl,.inl ?_⟩
    rintro ⟨t,_,_,o,e⟩
    obtain ⟨u,v⟩:=(together invariant o).mp e
    exact u (open_steps_iff.mp h t o v)
  intro q
  by_contra no
  obtain ⟨x,m,b⟩:=bad_unit no
  obtain ⟨n,l,r⟩:=q x
  have e:=repeated j k invariant m b l
  exact r.elim (fun w => w e.1) (fun w => w e.2)

theorem simultaneous_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∃ L : ℕ, ∀ t : ℕ,
      L≤ t → t%2=1 → ¬Flip Reach (X t) (X t+1) ∨ ¬Flip Reach (Y t) (Y t+2) := by
  constructor
  · intro h
    refine ⟨0,fun t _ _ => .inl (fun w => w.1 ?_)⟩
    exact collatz_of_open_steps h.1 h.2 _ (by unfold X x0;omega)
  rintro ⟨L,q⟩
  obtain ⟨K,k,j⟩:=choose_local
  apply (scale j k).mpr
  intro N
  refine ⟨max L N,le_max_right ..,.inl ?_⟩
  rintro ⟨t,l,_,o,h⟩
  exact (q t ((le_max_left ..).trans l) o).elim (fun a => a h.1) (fun b => b h.2)

theorem adjacent_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ L : ℕ, ∀ z, L≤ z → ¬Flip Reach (x0 z) (x0 z+1) := by
  constructor
  · intro h
    exact ⟨0,fun z _ w => w.1 (collatz_of_open_steps h.1 h.2 _ (by unfold x0;omega))⟩
  rintro ⟨L,q⟩
  exact simultaneous_steps.mpr ⟨L,fun t l _ => .inl (q (248832*t) (by omega))⟩

theorem odd_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ L : ℕ, ∀ t, L≤ t → t%2=1 → ¬Flip Reach (Y t) (Y t+2) := by
  constructor
  · intro h
    exact ⟨0,fun t _ _ w => w.1 (collatz_of_open_steps h.1 h.2 _ (by unfold Y;omega))⟩
  rintro ⟨L,q⟩
  exact simultaneous_steps.mpr ⟨L,fun t l o => .inr (q t l o)⟩

theorem eleven_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ L : ℕ, ∀ z, L≤ z → Reach (11+2187*z) → Reach (11+2304*z) := by
  rw [adjacent_steps]
  constructor
  · rintro ⟨L,h⟩
    exact ⟨L,fun z l a => Classical.byContradiction fun b =>
      h z l ((offset invariant z).mpr ⟨b,a⟩)⟩
  rintro ⟨L,h⟩
  refine ⟨L,fun z l q => ?_⟩
  obtain ⟨a,b⟩:=(offset invariant z).mp q
  exact a (h z l b)

/- One binary child, and the rank of its visits. -/
def A (z : ℕ) := 11+2187*z
def B (z : ℕ) := 4+729*z
def Rule (P : ℕ → Prop) (z : ℕ) := P (A z) → P (B z)
def Earlier (P : ℕ → Prop) (z : ℕ) := ∀ w, w< z → Rule P w

theorem binary (i : Inv P) (z : ℕ) : P (2*B z-1) ↔ P (A z) := by
  rw [show 2*B z-1=1+2*(3+729*z) by unfold B;omega,
      show A z=2+3*(3+729*z) by unfold A;omega]
  exact odd_step i _

theorem parent (i : Inv P) (z : ℕ) : P (11+2304*z) ↔ P (B z) :=
  contact (f:=⟨11,2304⟩) (g:=⟨4,729⟩) (a:=8) (b:=0) i (by decide +kernel) z

theorem rule_steps : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∃ L, ∀ z, L≤ z → Rule Reach z := by
  rw [eleven_steps]
  exact ⟨fun ⟨l,h⟩ => ⟨l,fun z e v => (parent invariant z).mp (h z e v)⟩,
    fun ⟨l,h⟩ => ⟨l,fun z e v => (parent invariant z).mpr (h z e v)⟩⟩

theorem binary_steps : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∃ L : ℕ, ∀ n, L≤ n → n%729=4 → Reach (2*n-1) → Reach n := by
  constructor
  · exact fun h => ⟨0,fun n _ o _ => collatz_of_open_steps h.1 h.2 n (by omega)⟩
  rintro ⟨L,h⟩
  exact rule_steps.mpr ⟨L,fun z l v =>
    h (B z) (by unfold B;omega) (by unfold B;omega) ((binary invariant z).mpr v)⟩

variable {m d r j h w : ℕ}

def Hits (a b : ℕ) :=
  ∃ j c e, run j ⟨a,b⟩=some ⟨c,e⟩ ∧ (c=1 ∨ c=2)

def Center (r m : ℕ) :=
  0< m ∧ Hits (A r) (2187*m) ∧ Hits (B r) (729*m)

theorem small_exchange (i : Inv P) (l : a=1 ∨ a=2) (u : ℕ) :
    P (a+4*u) ↔ P (a+3*u) := by
  rcases l with rfl|rfl
  · exact exchange i _
  rw [show 2+4*u=2*(1+2*u) by omega]
  exact (i.twice _).trans (odd_step i _)

theorem power_exchange (i : Inv P) (l : a=1 ∨ a=2) (d u : ℕ) :
    P (a+4^d*u) ↔ P (a+3^d*u) := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',pow_succ' (3:ℕ),Nat.mul_assoc,Nat.mul_assoc]
    refine (small_exchange i l _).trans ?_
    rw [Nat.mul_left_comm (3:ℕ) (4^d),Nat.mul_left_comm (3:ℕ) (3^d)]
    exact ih (3*u)

theorem shrink (i : Inv P) (e : Hits a b) (d u : ℕ) :
    P (a+b*(4^d*u)) ↔ P (a+b*(3^d*u)) := by
  obtain ⟨j,c,k,v,l⟩:=e
  apply (run_ok i v _).trans
  apply Iff.trans _ (run_ok i v _).symm
  simp only [val,Nat.mul_left_comm k (4^d),Nat.mul_left_comm k (3^d)]
  exact power_exchange i l _ _

theorem move (i : Inv P) (c : Center r m) (d u : ℕ) :
    (P (A (r+m*(4^d*u))) ↔ P (A (r+m*(3^d*u)))) ∧
    (P (B (r+m*(4^d*u))) ↔ P (B (r+m*(3^d*u)))) := by
  have q:=shrink i c.2.1 d u
  have p:=shrink i c.2.2 d u
  simp only [A,B,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] at q p ⊢
  exact ⟨q,p⟩

theorem save (c : Center r m) (p : 0< d) (b : 0< u) :
    r+m*(3^d*u)< r+m*(4^d*u) := by
  have k : (3:ℕ)^d<4^d := Nat.pow_lt_pow_left (by decide) p.ne'
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right k b) c.1) _

def Discount (z : ℕ) :=
  ∃ r m d u, Center r m ∧ 0< d ∧ 0< u ∧ z=r+m*(4^d*u)

theorem discounted (i : Inv P) (l : Earlier P z) (a : Discount z) :
    Rule P z := by
  obtain ⟨r,m,d,u,c,p,b,rfl⟩:=a
  obtain ⟨f,g⟩:=move i c d u
  exact fun q => g.mpr (l _ (save c p b) (f.mp q))

theorem zero_center : Center 0 512 := by
  exact ⟨by decide,⟨9,2,177147,by decide +kernel,.inr rfl⟩,
    ⟨1,2,186624,by decide +kernel,.inr rfl⟩⟩

theorem at_zero (p : 0< u) : Discount (2048*u) := by
  exact ⟨0,512,1,u,zero_center,by decide,p,by norm_num;omega⟩

/- The intervening clocks can be chosen separately for each link.
The two recursive calls in chain are both paid at z. -/
inductive Route (z : ℕ) : ℕ → ℕ → Prop where
  | endAt {f g : Form} {h j : ℕ} (t : ℕ) (c : Contact f g h j) :
      Route z (val f t) (val g t)
  | via {f g : Form} {h j w y : ℕ} (t : ℕ) (c : Contact f g h j)
      (e : val g t=A w) (l : w< z) (tail : Route z (B w) y) :
      Route z (val f t) y

theorem use_route (i : Inv P) (l : Earlier P z) (q : Route z x y) : P x → P y := by
  induction q with
  | endAt t c => exact (contact i c t).mp
  | via t c e b _ ih =>
    intro a
    have h:=(contact i c t).mp a
    rw [e] at h
    exact ih (l _ b h)

def af (r m : ℕ) : Form := ⟨A r,2187*m⟩
def bf (r m : ℕ) : Form := ⟨B r,729*m⟩

theorem aval (r m t : ℕ) : A (r+m*t)=val (af r m) t := by
  simp only [val,af,A,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem bval (r m t : ℕ) : B (r+m*t)=val (bf r m) t := by
  simp only [val,bf,B,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

def Path (z : ℕ) := Route z (A z) (B z)

theorem free_path (e : Contact (af r m) (bf r m) h j) (t : ℕ) :
    Path (r+m*t) := by
  unfold Path
  rw [aval,bval]
  exact .endAt t e

theorem zero_path : Path 0 := by
  exact free_path (r:=0) (m:=0) (h:=8) (j:=0) (by decide +kernel) 0

theorem direct (u : ℕ) : Path (7+16*u) :=
  free_path (h:=4) (j:=4) (by decide +kernel) u

theorem help_one {v l p q : ℕ} (s : v< r) (b : l≤ m)
    (e : Contact (af r m) (af v l) h j)
    (f : Contact (bf v l) (bf r m) p q) (u : ℕ) : Path (r+m*u) := by
  unfold Path
  rw [aval,bval]
  refine .via (w:=v+l*u) u e (aval _ _ _).symm ?_ ?_
  · have:=Nat.mul_le_mul_right u b
    omega
  rw [bval]
  exact .endAt u f

theorem one (u : ℕ) : Path (8+256*u) :=
  help_one (v:=6) (l:=192) (h:=8) (j:=6) (p:=1) (q:=3) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) u

theorem steeper (u : ℕ) : Path (354+512*u) :=
  help_one (v:=56) (l:=81) (h:=9) (j:=0) (p:=0) (q:=9) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) u

theorem chain (u : ℕ) : Path (96+1024*u) := by
  unfold Path
  rw [aval,bval]
  refine .via (w:=81+864*u) (g:=af 81 864) (h:=10) (j:=5)
    u (by decide +kernel) (aval _ _ _).symm (by omega) ?_
  rw [bval]
  refine .via (w:=72+768*u) (g:=af 72 768) (h:=1) (j:=4)
    u (by decide +kernel) (aval _ _ _).symm (by omega) ?_
  rw [bval]
  exact .endAt (h:=1) (j:=3) u (by decide +kernel)

def Remaining (P : ℕ → Prop) :=
  ∀ z, Earlier P z → ¬Discount z → ¬Path z → Rule P z

theorem sufficient (i : Inv P) (h : Remaining P) (z : ℕ) : Rule P z := by
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    by_cases a : Discount z
    · exact discounted i ih a
    by_cases b : Path z
    · exact use_route i ih b
    exact h z ih a b

theorem remaining_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Reach := by
  constructor
  · exact fun h z _ _ _ _ => collatz_of_open_steps h.1 h.2 _ (by unfold B;omega)
  exact fun h => rule_steps.mpr ⟨0,fun z _ => sufficient invariant h z⟩


#print axioms swap
#print axioms at_eleven
#print axioms flip_iff
#print axioms offset
#print axioms paired
#print axioms odd_pair
#print axioms odd_swap
#print axioms together
#print axioms size
#print axioms repeated
#print axioms bad_unit
#print axioms scale
#print axioms simultaneous_steps
#print axioms adjacent_steps
#print axioms odd_steps
#print axioms eleven_steps
#print axioms binary
#print axioms parent
#print axioms rule_steps
#print axioms binary_steps
#print axioms small_exchange
#print axioms power_exchange
#print axioms shrink
#print axioms move
#print axioms save
#print axioms discounted
#print axioms zero_center
#print axioms at_zero
#print axioms use_route
#print axioms aval
#print axioms bval
#print axioms free_path
#print axioms zero_path
#print axioms direct
#print axioms help_one
#print axioms one
#print axioms steeper
#print axioms chain
#print axioms sufficient
#print axioms remaining_steps
end CollatzConjecture.SignedPower.AdjacentSwap

import Collatz.Ledger.HLRestartLoose

/-!
# Independent affine substitutions of unbounded lengths

Each piece starts with a common run of units followed by a 2
on the output. Outside these initial runs, output unit strings
are bounded. The centered mass ratio and total date are checked
at the end of each piece. No bound on intermediate affine data,
word lengths or the number of distinct pairs is required.
-/

namespace CollatzConjecture.HLRestartPalette

open HLScopeFilter HLScopeRange HLPriority HLPrimePacket HLGridBound
open HLBlockRestart HLRestartAffine HLRestartModuli
open HLFlatPrimitive (Twos)
open HLRestartLoose (Anchored)

variable {e f x y g w c p m : Seq} {L : List Test}
variable {a b r h B N K i j k u n d : ℕ} {A : Chart}

structure Piece (a b h B : ℕ) (e w : Seq) (p n : ℕ) : Prop where
  room : p<n
  flat : ∀ j<p, e j=1 ∧ w j=1
  two : w p=2
  bounds : ∀ j<n, 0<w j ∧ w j ≤ B
  limit : ∀ j, p ≤ j → j+h ≤ n → ∃ k, j ≤ k ∧ k<j+h ∧ w k ≠ 1
  cut : Cut (center a b) e w n

structure Boundaries (c p : Seq) : Prop where
  start : c 0=0
  inc : StrictMono c
  long : ∀ j, ∃ i, j ≤ p i

def Palette (a b h B : ℕ) (e : Seq) : Prop :=
  ∃ c p, Boundaries c p ∧ ∀ i, ∃ w,
    Piece a b h B (drop e (c i)) w (p i) (c (i+1)-c i)

structure Map (a b h B : ℕ) (e f c p : Seq) : Prop extends Boundaries c p where
  pieces : ∀ i, Piece a b h B (drop e (c i)) (drop f (c i)) (p i) (c (i+1)-c i)

theorem congruent (z : ∀ j<n, e j=f j) :
    date e n=date f n ∧ offset e n=offset f n := by
  induction n with
  | zero => simp [date,offset]
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (fun j l => z j (by omega))
    rw [date,date,u,z n (by omega),offset,offset,u,v]
    exact ⟨rfl,rfl⟩

theorem Piece.replace (v : Piece a b h B e f d n) (z : ∀ j<n, f j=w j) :
    Piece a b h B e w d n := by
  refine ⟨v.room,fun j p => ?_,?_,fun j l => ?_,?_,?_⟩
  · rw [←z j (p.trans v.room)]
    exact v.flat _ p
  · rw [←z d v.room,v.two]
  · rw [←z j l]
    exact v.bounds _ l
  · intro j p l
    obtain ⟨i,g,m,t⟩ := v.limit j p l
    exact ⟨i,g,m,by rwa [←z i (m.trans_le l)]⟩
  obtain ⟨t,q⟩ := congruent z
  exact ⟨t.symm.trans v.cut.time,by rw [←q]; exact v.cut.scale⟩

theorem Boundaries.locate (v : Boundaries c p) (i : ℕ) : ∃ j, c j ≤ i ∧ i<c (j+1) := by
  induction i with
  | zero => exact ⟨0,v.start.le,by simpa [v.start] using v.inc (Nat.lt_succ_self 0)⟩
  | succ i ih =>
    obtain ⟨j,l,u⟩ := ih
    by_cases a : i+1<c (j+1)
    · exact ⟨j,by omega,a⟩
    exact ⟨j+1,by omega,lt_of_eq_of_lt (by omega : i+1=c (j+1)) (v.inc (Nat.lt_succ_self _))⟩

theorem realize (v : Palette a b h B e) : ∃ f c p, Map a b h B e f c p := by
  classical
  obtain ⟨c,p,z,r⟩ := v
  choose w t using r
  choose loc l u using z.locate
  let f (n : ℕ) := w (loc n) (n-c (loc n))
  refine ⟨f,c,p,z,fun i => (t i).replace ?_⟩
  intro j hj
  have lo := l (c i+j)
  have hi := u (c i+j)
  have eq : loc (c i+j)=i := by
    apply le_antisymm
    · by_contra! b
      have : c (i+1) ≤ c (loc (c i+j)) := z.inc.monotone b
      omega
    by_contra! b
    have : c (loc (c i+j)+1) ≤ c i := z.inc.monotone b
    omega
  simp [drop,f,eq]

theorem Map.out (v : Map a b h B e f c p) (j : ℕ) : 0<f j ∧ f j ≤ B := by
  obtain ⟨i,l,t⟩ := v.locate j
  have z := (v.pieces i).bounds (j-c i) (by omega)
  rwa [drop,Nat.add_sub_of_le l] at z

theorem Map.twos (v : Map a b h B e f c p) : Twos f := by
  intro n
  obtain ⟨i,u⟩ := v.long (2*n)
  refine ⟨c i+p i-n,by omega,fun j l t => ?_,?_⟩
  · have q := ((v.pieces i).flat (j-c i) (by omega)).2
    rwa [drop,Nat.add_sub_of_le (by omega : c i ≤ j)] at q
  rw [Nat.sub_add_cancel (by omega : n ≤ c i+p i)]
  exact (v.pieces i).two

theorem Map.cut (v : Map a b h B e f c p) (i : ℕ) : Cut (center a b) e f (c i) := by
  induction i with
  | zero =>
    rw [v.start]
    exact ⟨rfl,by simp [offset,date]⟩
  | succ i ih =>
    have t := ih.join (v.pieces i).cut
    rwa [Nat.add_sub_of_le (v.inc.monotone (Nat.le_succ i))] at t

theorem Map.covered (v : Map a b h B e f c p) (bp : 0<b) : Covered (center a b) e f := by
  have inc : StrictMono (date f) := strictMono_nat_of_lt_succ fun i => by
    rw [date]
    exact Nat.lt_add_of_pos_right (v.out i).1
  obtain ⟨r,w,t,eq⟩ := Nat.exists_eq_two_pow_mul_odd bp.ne'
  intro n
  let i := r+date f n
  have s : r+date f n ≤ c i := v.inc.id_le i
  exact ⟨_,c i,center a b,(inc.id_le n).trans ((Nat.le_add_left _ _).trans s),
    (v.cut i).link,r,w,eq,Nat.coprime_two_right.mpr t,s.trans (inc.id_le _)⟩

#print axioms congruent
#print axioms Piece.replace
#print axioms realize
#print axioms Map.twos
#print axioms Map.cut
#print axioms Map.covered

theorem unit_cut (v : ∀ j<n, e j=1 ∧ f j=1) : Cut (center a b) e f n := by
  induction n with
  | zero => exact ⟨rfl,by simp [offset,date]⟩
  | succ n ih =>
    have s := ih (fun j t => v j (by omega))
    apply s.join
    obtain ⟨u,w⟩ := v n (by omega)
    rw [center_cut]
    simp [pulse,date,offset,drop,u,w]

theorem Map.anchor (v : Map a b h B e f c p) (co : N.Coprime b) :
    Anchored N a e f (center a b) := by
  intro n
  refine ⟨2*n+h+1,fun j z => ?_⟩
  obtain ⟨i,l,t⟩ := v.locate j
  have w := v.pieces i
  have a₂ : f (c i+p i)=2 := w.two
  have right : j+2*n+h+1 ≤ c i+p i := by
    by_contra! bad
    by_cases lo : j ≤ c i+p i+(2*n+h+1)
    · have := z.2 (c i+p i) lo (by omega)
      omega
    obtain ⟨k,u,s,r⟩ := w.limit (j-c i-h) (by omega) (by omega)
    exact r (z.2 (c i+k) (by omega) (by omega))
  have mark (k : ℕ) (s : c i ≤ k) (u : k < c i+p i) : e k=1 ∧ f k=1 := by
    have t := w.flat (k-c i) (by omega)
    rwa [drop,drop,Nat.add_sub_of_le s] at t
  have cut : Cut (center a b) e f (j+n) := by
    have q := (v.cut i).join (unit_cut (n:=j+n-c i) (fun k s => w.flat k (by omega)))
    rwa [Nat.add_sub_of_le (by omega : c i ≤ j+n)] at q
  refine ⟨j+n,j+n,center a b,cut.link,⟨?_,?_⟩,co,?_,Or.inr ⟨dvd_refl a,?_⟩⟩
  · exact fun k s u => (mark k (by omega) (by omega)).2
  · intro k s u
    omega
  · simp [center]
  exact ⟨by omega,fun k s u => (mark k (by omega) (by omega)).1⟩

theorem Map.opening (v : Map a (2^r) h B e f c p) (hx : Marks x e) (ap : 0<a) :
    ∃ z, At (center a (2^r)) (x 0) z := by
  have dv : 2^r ∣ a*(x 0+1) := by
    have k := v.cut r
    have z := ((center_cut _ _ _ _ _).mp k).2
    have y := HLRestartCharge.mass hx 0 (c r)
    rw [show drop e 0=e by funext i; simp [drop],zero_add] at y
    have left : (2:ℤ)^r ∣ (a:ℤ)*pulse e (c r) := by
      rw [←z]
      push_cast
      exact dvd_mul_right _ _
    have right : (2:ℤ)^r ∣ (a:ℤ)*((2:ℤ)^date e (c r)*((x (c r):ℤ)+1)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _
        ((v.inc.id_le r).trans (hx.inc.id_le _))) _) _
    have t : (2:ℤ)^r ∣ 3^(c r)*((a:ℤ)*((x 0:ℤ)+1)) := by
      have g := dvd_sub right left
      rw [y] at g
      convert g using 1
      ring
    apply ((show (2:ℕ).Coprime 3 by decide).pow_left r |>.pow_right (c r)).dvd_of_dvd_mul_left
    exact_mod_cast t
  obtain ⟨z,u⟩ := dv
  have zp : 0<z := Nat.pos_of_mul_pos_left (by rw [←u]; positivity : 0<2^r*z)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zp.ne'
  exact ⟨j,(at_center _ _ _ _).mpr u.symm⟩

theorem no_charge (pos : 0<N) (z : Preferred (test K N) L m g)
    (mem : test K N ∈ L) (j : keep (tests L) g e) (hx : Marks x e)
    (ap : 0<a) (v : Palette a (2^r) h B e)
    (two : N.Coprime 2) (three : N.Coprime 3) (un : u ∣ N) (ua : u ∣ a^k)
    (w : HLRestartCharge.Charge u e) : False := by
  obtain ⟨f,c,p,q⟩ := realize v
  obtain ⟨x₀,t⟩ := q.opening hx ap
  have b : 0<2^r := by positivity
  exact HLRestartLoose.no_charge pos z mem j hx (q.covered b) b (z:=x₀) t
    (fun i => (q.out i).1) q.twos ⟨B,fun i => (q.out i).2⟩
    (q.anchor (two.pow_right r)) two three un ua w

#print axioms unit_cut
#print axioms Map.anchor
#print axioms Map.opening
#print axioms no_charge

end CollatzConjecture.HLRestartPalette

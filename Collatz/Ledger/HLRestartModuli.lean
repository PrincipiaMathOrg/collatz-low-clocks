import Collatz.Ledger.HLLevelEscape
import Collatz.Ledger.HLRestartCharge

/-!
# A single modulus at all bounded returns to long runs ending in two

Pick the greatest divisor of N clearing all deep centers of some
bounded Twos escape. At that choice, a scale a/b returning to Twos
with b coprime to N forces every divisor of N supported on a to
clear the input. This works for all such scales on the same witness.
-/

namespace CollatzConjecture.HLRestartModuli

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLGridBound
open HLPrimePacket HLForcedReset HLRestartAffine
open HLRestartDepth (Centered centered)
open HLRestartCenter (Clears)
open HLFlatPrimitive (Twos)
open HLTwosPriority (preferred)

variable {x e m g y f s : Seq} {D : ℕ → ℤ} {L : List Test}
variable {N K t d a b r C q k u : ℕ}

def Possible (d : ℕ) : Prop :=
  Available (fun e => Twos e ∧ Bounded e ∧ Centered d e)

def Best (N : ℕ) (e : Seq) : Prop :=
  Bounded e ∧ ∃ d, d ∣ N ∧ Centered d e ∧ ∀ t, t ∣ N → Possible t → t ≤ d

theorem Best.tail (h : Best N e) (i : ℕ) : Best N (drop e i) := by
  obtain ⟨⟨B,v⟩,d,p,c,z⟩ := h
  exact ⟨⟨B,fun n => v (i+n)⟩,d,p,c.tail i,z⟩

theorem Best.pre (h : Best N e) (j : ℕ) : Best N (cons j e) := by
  obtain ⟨b,d,p,c,z⟩ := h
  exact ⟨HLScopeAdaptive.bounded_cons b j,d,p,c.pre j,z⟩

def top (N : ℕ) : Test :=
  HLFlatPrimitive.gate (Best N) (fun h i => h.tail i)

open Classical in
noncomputable def test (K N : ℕ) : Test :=
  if Available preferred.holds then top N else HLTwosPriority.test K

theorem stable (K N : ℕ) : Prefix (test K N) := by
  unfold test
  split
  · exact HLFlatPrimitive.stable _ _ (fun h j => h.pre j)
  exact HLTwosPriority.test_stable K

theorem available (pos : 0<N) (v : Available preferred.holds) : Available (top N).holds := by
  classical
  let P (n : ℕ) := ∃ d, d ∣ N ∧ Possible d ∧ N-d=n
  have ok : ∃ n, P n := by
    obtain ⟨x,e,hx,u,w,b⟩ := v
    exact ⟨N-1,1,one_dvd _,⟨x,e,hx,u,w,b,centered hx ⟨0,fun _ _ => one_dvd _⟩⟩,rfl⟩
  obtain ⟨d,p,⟨x,e,hx,u,w,b,c⟩,a⟩ := Nat.find_spec ok
  refine ⟨x,e,hx,u,w,b,d,p,c,fun t l h => ?_⟩
  have := Nat.find_min' ok (show P (N-t) from ⟨t,l,h,rfl⟩)
  have := Nat.le_of_dvd pos l
  omega

theorem selected (pos : 0<N) (h : Preferred (test K N) L m g) (mem : test K N ∈ L)
    (j : keep (tests L) g e) (v : Available preferred.holds) : Twos e ∧ Best N e := by
  unfold test at h mem
  simp only [v,↓reduceIte] at h mem
  exact j (top N) (by simp [tests,mem]) (h.priority (available pos v))

theorem old (pos : 0<N) (h : Preferred (test K N) L m g) (mem : test K N ∈ L)
    (le : 2 ≤ K) (j : keep (tests L) g e) (hx : Marks x e)
    (esc : HasUnboundedOrbit (x 0)) : HLJointEscape.Survivor K x e := by
  by_cases v : Available preferred.holds
  · obtain ⟨t,b,_⟩ := selected pos h mem j v
    exact ⟨HLTwosPriority.not_packet t,HLTwosPriority.not_mixed t,fun u => (u b).elim,
      fun _ _ => ⟨b,HLTwosPriority.good t⟩,fun u => (u b).elim,fun u => (u b).elim⟩
  unfold test at h mem
  simp only [v,↓reduceIte] at h mem
  exact HLTwosPriority.survives h mem le hx esc j

theorem image (hx : Marks x e) (esc : HasUnboundedOrbit (x 0)) (bd : Bounded e)
    (p : Path e f s D a b r C)
    (bq : b=q*3^t) (start : (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0) (tw : Twos f) :
    ∃ i y, Marks y (drop f i) ∧ HasUnboundedOrbit (y 0) ∧
      Twos (drop f i) ∧ Bounded (drop f i) ∧
      HLRestartFlats.Reaches y (drop f i) (drop x i) (drop e i) b a := by
  obtain ⟨i,z,v⟩ := HLRestartSmooth.opening p hx esc bq start
  have hy := HLScopeCommon.shift hx i
  have un := HLScopeCommon.unb_shift hx esc i
  have path := HLRestartSmooth.tail p i
  obtain ⟨y,hm,u,_,w⟩ := path.visitor hy un (z:=z) v
  obtain ⟨B,d⟩ := HLTwosPriority.bounded bd p
  exact ⟨i,y,hm,u,tw.tail i,⟨B,fun n => d (i+n)⟩,(HLRestartFlats.contacts path hy hm w).2⟩

theorem restart (pos : 0<N) (h : Preferred (test K N) L m g) (mem : test K N ∈ L)
    (j : keep (tests L) g e) (hx : Marks x e)
    (esc : HasUnboundedOrbit (x 0)) (bd : Bounded e) (p : Path e f s D a b r C)
    (bq : b=q*3^t) (start : (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0) (tw : Twos f) : Twos e := by
  obtain ⟨_,y,hy,v,w,b,_⟩ := image hx esc bd p bq start tw
  exact (selected pos h mem j ⟨y,_,hy,v,w,b⟩).1

theorem kept (pos : 0<N) (h : Preferred (test K N) L m g) (mem : test K N ∈ L)
    (le : 2 ≤ K) (j : keep (tests L) g e) (hx : Marks x e)
    (esc : HasUnboundedOrbit (x 0)) : HLLevelEscape.Kept K x e := by
  have v := old pos h mem le j hx esc
  refine ⟨v,?_,fun bd {_ _ _ _ _ _ _ _ _} p bq start tw =>
    restart pos h mem j hx esc bd p bq start tw⟩
  intro flag c
  by_cases bd : Bounded e
  swap
  · exact v.eleven bd c
  obtain ⟨f,s,D,t,_,_,z,l⟩ := HLFlatLevels.path (a:=11) (b:=1) c (by decide) (by decide)
    (fun _ => HLLevelEleven.read)
  exact l.absent (restart pos h mem j hx esc bd t (q:=1) (t:=0) (by decide) (by simp)
    (l.emit (flag.resolve_left (not_not.mpr bd))))

#print axioms stable
#print axioms available
#print axioms selected
#print axioms image
#print axioms restart
#print axioms kept

/-- The modulus that clears the caller can be chosen independently
of the particular comparison and of the numerator and denominator. -/
def Maximal (N d : ℕ) (x e : Seq) : Prop :=
  d ∣ N ∧ Clears x e 1 d ∧ ∀ u, u ∣ N → Possible u → u ≤ d

theorem maximal (hx : Marks x e) (h : Best N e) : ∃ d, Maximal N d x e := by
  obtain ⟨_,d,p,c,w⟩ := h
  have z : drop e 0=e := by funext i; simp [drop]
  refine ⟨d,p,?_,w⟩
  rw [←z]
  exact c 0 x (z.symm ▸ hx)

theorem Maximal.price (h : Maximal N d x e)
    (hy : Marks y f) (v : HasUnboundedOrbit (y 0))
    (tw : Twos f) (bd : Bounded f)
    (c : HLRestartFlats.Reaches y f (drop x k) (drop e k) b a)
    (un : u ∣ N) (ua : u ∣ d*a) (two : u.Coprime 2) (cb : u.Coprime b) : u ≤ d := by
  apply h.2.2 _ un
  refine ⟨y,f,hy,v,tw,bd,centered hy ?_⟩
  obtain ⟨B,t⟩ := h.2.1.tail k
  obtain ⟨r,m⟩ := c
  obtain ⟨j,p⟩ := m B
  refine ⟨j,fun i z => ?_⟩
  obtain ⟨w,g⟩ := p i z
  have s := t i w
  rw [one_mul] at s ⊢
  apply (cb.mul_right (two.pow_right r)).dvd_of_dvd_mul_left
  apply dvd_trans _ g
  rw [mul_comm]
  exact dvd_trans ua (mul_dvd_mul s (dvd_refl _))

theorem Maximal.saturated (pos : 0<N) (h : Maximal N d x e)
    (hy : Marks y f) (v : HasUnboundedOrbit (y 0))
    (tw : Twos f) (bd : Bounded f)
    (c : HLRestartFlats.Reaches y f (drop x k) (drop e k) b a)
    (two : N.Coprime 2) (cb : N.Coprime b) : (N/d).Coprime a := by
  let z := Nat.gcd (N/d) a
  have zz : d*z ∣ N := by
    have w := Nat.mul_dvd_mul_left d (Nat.gcd_dvd_left (N/d) a)
    rwa [Nat.mul_div_cancel' h.1] at w
  have dp : 0<d := Nat.pos_of_dvd_of_pos h.1 pos
  have l := h.price hy v tw bd c zz (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right _ _))
    (two.of_dvd_left zz) (cb.of_dvd_left zz)
  have ub : z ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa only [mul_one] using l : d*z ≤ d*1) dp
  have zp : 0<z := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_left _ d) zz) pos
  exact Nat.coprime_iff_gcd_eq_one.mpr (by change z=1; omega)

theorem Maximal.clears (h : Maximal N d x e) (c : (N/d).Coprime a)
    (un : u ∣ N) (ua : u ∣ a^k) : Clears x e 1 u := by
  have co := ((c.pow_right k).symm.of_dvd_left ua)
  have q : u ∣ d := co.dvd_of_dvd_mul_right (by rwa [Nat.mul_div_cancel' h.1])
  obtain ⟨B,g⟩ := h.2.1
  exact ⟨B,fun i w => dvd_trans q (g i w)⟩

theorem force (pos : 0<N) (h : Preferred (test K N) L m g) (mem : test K N ∈ L)
    (j : keep (tests L) g e) (hx : Marks x e)
    (esc : HasUnboundedOrbit (x 0)) (bd : Bounded e) (p : Path e f s D a b r C)
    (bq : b=q*3^t) (start : (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0) (tw : Twos f)
    (two : N.Coprime 2) (cb : N.Coprime b) (un : u ∣ N) (ua : u ∣ a^k) :
    Clears x e 1 u := by
  obtain ⟨i,y,hy,v,w,b,c⟩ := image hx esc bd p bq start tw
  obtain ⟨d,z⟩ := maximal hx (selected pos h mem j ⟨y,_,hy,v,w,b⟩).2
  exact z.clears (z.saturated pos hy v w b c two cb) un ua

theorem no_charge (pos : 0<N) (h : Preferred (test K N) L m g) (mem : test K N ∈ L)
    (j : keep (tests L) g e) (hx : Marks x e)
    (esc : HasUnboundedOrbit (x 0)) (bd : Bounded e) (p : Path e f s D a b r C)
    (bq : b=q*3^t) (start : (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0) (tw : Twos f)
    (two : N.Coprime 2) (cb : N.Coprime b) (un : u ∣ N) (ua : u ∣ a^k)
    (three : u.Coprime 3) (w : HLRestartCharge.Charge u e) : False :=
  w.no_clear hx (two.of_dvd_left un) three
    (force pos h mem j hx esc bd p bq start tw two cb un ua)

#print axioms maximal
#print axioms Maximal.price
#print axioms Maximal.saturated
#print axioms Maximal.clears
#print axioms force
#print axioms no_charge

end CollatzConjecture.HLRestartModuli

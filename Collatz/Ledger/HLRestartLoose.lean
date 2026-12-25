import Collatz.Ledger.HLRestartModuli

/-!
# Unbounded affine links detected at sparse flat contacts

No bound on the chart alphabet or on the separation, size or drift
of the cuts. The output is bounded and has arbitrarily long unit
runs ending in a two. This supplies unboundedness of a realized
visitor independently of any comparison of sizes.
-/

namespace CollatzConjecture.HLRestartLoose

open HLScopeFilter HLScopeRange HLPriority HLPrimePacket HLGridBound
open HLRestartAffine HLRestartModuli
open HLRestartCenter (Clears)
open HLRestartFlats (Interior)
open HLRestartSpike (Ones)
open HLFlatPrimitive (Twos)
open HLRestartDepth (centered)

variable {x y e f m g : Seq} {A B : Chart} {L : List Test}
variable {a b i j k n z u d K N : ℕ}

def SameRun (f : Seq) (j k : ℕ) : Prop :=
  Ones f j (k-j) ∧ Ones f k (j-k)

theorem SameRun.move (s : SameRun f j k) (hy : Marks y f)
    (two : u.Coprime 2) (three : u.Coprime 3) (v : u ∣ y k+1) : u ∣ y j+1 := by
  rcases le_total j k with h|h
  · have t := HLRestartPadic.flat hy s.1
    rw [Nat.add_sub_of_le h] at t
    apply (three.pow_right (k-j)).dvd_of_dvd_mul_left
    rw [←t]
    exact dvd_mul_of_dvd_right v _
  have t := HLRestartPadic.flat hy s.2
  rw [Nat.add_sub_of_le h] at t
  apply (two.pow_right (j-k)).dvd_of_dvd_mul_left
  rw [t]
  exact dvd_mul_of_dvd_right v _

structure Anchor (N a : ℕ) (e f : Seq) (A : Chart) (j k i n : ℕ) (B : Chart) : Prop where
  link : Link A B e f i k
  run : SameRun f j k
  clear : N.Coprime B.b
  center : (N:ℤ) ∣ B.c+B.b-B.a
  input : N ∣ B.a ∨ (a ∣ B.a ∧ Interior e i n)

/-- The matched input and output odd indices can be arbitrary.
Their distances from the marked output interior need no bound. -/
def Anchored (N a : ℕ) (e f : Seq) (A : Chart) : Prop :=
  ∀ n, ∃ t, ∀ j, Interior f j t → ∃ k i B, Anchor N a e f A j k i n B

theorem Anchor.at_mark (h : Anchor N a e f A j k i n B)
    (hy : Marks y f) (v : At B (x i) (y k))
    (c : ∀ i, Interior e i n → d ∣ 1*(x i+1))
    (un : u ∣ N) (ua : u ∣ d*a) (two : u.Coprime 2) (three : u.Coprime 3) :
    u ∣ y j+1 := by
  apply h.run.move hy two three
  apply (h.clear.of_dvd_left un).dvd_of_dvd_mul_left
  have q : u ∣ B.a*(x i+1) := by
    rcases h.input with p|⟨p,w⟩
    · exact dvd_mul_of_dvd_left (dvd_trans un p) _
    have t := c i w
    rw [one_mul] at t
    rw [mul_comm]
    exact dvd_trans ua (mul_dvd_mul t p)
  have div : (u:ℤ) ∣ (B.b:ℤ)*((y k:ℤ)+1) := by
    have t : (B.b:ℤ)*((y k:ℤ)+1) =
        (B.a:ℤ)*((x i:ℤ)+1)+(B.c+B.b-B.a) := by
      unfold At at v
      rw [mul_add,v]
      ring
    rw [t]
    exact dvd_add (by exact_mod_cast q) (dvd_trans (by exact_mod_cast un) h.center)
  exact_mod_cast div

theorem Anchored.transfer (h : Anchored N a e f A)
    (hy : Marks y f) (v : ∀ i k B, Link A B e f i k → At B (x i) (y k))
    (c : Clears x e 1 d) (un : u ∣ N) (ua : u ∣ d*a)
    (two : u.Coprime 2) (three : u.Coprime 3) : Clears y f 1 u := by
  obtain ⟨n,c⟩ := c
  obtain ⟨t,p⟩ := h n
  refine ⟨t,fun j w => ?_⟩
  obtain ⟨k,i,B,r⟩ := p j w
  rw [one_mul]
  exact r.at_mark hy (v _ _ _ r.link) c un ua two three

theorem saturated (pos : 0<N) (h : Maximal N d x e)
    (hy : Marks y f) (esc : HasUnboundedOrbit (y 0))
    (tw : Twos f) (bd : Bounded f)
    (v : ∀ i k B, Link A B e f i k → At B (x i) (y k))
    (r : Anchored N a e f A) (two : N.Coprime 2) (three : N.Coprime 3) :
    (N/d).Coprime a := by
  let z := Nat.gcd (N/d) a
  have zz : d*z ∣ N := by
    have w := Nat.mul_dvd_mul_left d (Nat.gcd_dvd_left (N/d) a)
    rwa [Nat.mul_div_cancel' h.1] at w
  have dp : 0<d := Nat.pos_of_dvd_of_pos h.1 pos
  have t := r.transfer hy v h.2.1 zz (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right _ _))
    (two.of_dvd_left zz) (three.of_dvd_left zz)
  have l := h.2.2 _ zz ⟨y,f,hy,esc,tw,bd,centered hy t⟩
  have ub : z ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa only [mul_one] using l : d*z ≤ d*1) dp
  have zp : 0<z := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_left _ d) zz) pos
  exact Nat.coprime_iff_gcd_eq_one.mpr (by change z=1; omega)

theorem force (pos : 0<N) (h : Preferred (test K N) L m g) (mem : test K N ∈ L)
    (j : keep (tests L) g e) (hx : Marks x e)
    (co : Covered A e f) (ap : 0<A.b) (v : At A (x 0) z)
    (p : ∀ i, 0<f i) (tw : Twos f) (bd : Bounded f) (r : Anchored N a e f A)
    (two : N.Coprime 2) (three : N.Coprime 3) (un : u ∣ N) (ua : u ∣ a^k) :
    Clears x e 1 u := by
  obtain ⟨y,hy,_,w⟩ := co.realize hx p ap v
  have esc := HLRestartDecode.unbounded hy (HLTwosPriority.good (k:=0) tw)
  obtain ⟨d,t⟩ := maximal hx (selected pos h mem j ⟨y,_,hy,esc,tw,bd⟩).2
  exact t.clears (saturated pos t hy esc tw bd w r two three) un ua

theorem no_charge (pos : 0<N) (h : Preferred (test K N) L m g) (mem : test K N ∈ L)
    (j : keep (tests L) g e) (hx : Marks x e)
    (co : Covered A e f) (ap : 0<A.b) (v : At A (x 0) z)
    (p : ∀ i, 0<f i) (tw : Twos f) (bd : Bounded f) (r : Anchored N a e f A)
    (two : N.Coprime 2) (three : N.Coprime 3) (un : u ∣ N) (ua : u ∣ a^k)
    (w : HLRestartCharge.Charge u e) : False :=
  w.no_clear hx (two.of_dvd_left un) (three.of_dvd_left un)
    (force pos h mem j hx co ap v p tw bd r two three un ua)

#print axioms SameRun.move
#print axioms Anchor.at_mark
#print axioms Anchored.transfer
#print axioms saturated
#print axioms force
#print axioms no_charge

end CollatzConjecture.HLRestartLoose

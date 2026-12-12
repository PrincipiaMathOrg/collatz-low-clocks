import Collatz.Ledger.SignedShortcutClock

/-! # When a meeting at a terminating pair extends to an affine family

Consider the rays x+3^g z and y+2^h z through two positive integers
with known visits to 1. The two lower trajectories meet at fixed ordinary
clocks on a full binary subprogression through z=0 exactly when one signed
clock identity holds at those visits. This gives a criterion for completing
a two-arm reduction after an independently established upper return.
-/
namespace CollatzConjecture.OriginalTerminatingPairSlope

open Function
local notation "T" => shortcutStep

def signed (i x : ℕ) : ℤ := (i:ℤ)-2*(shortcutOddCount i x:ℤ)

private theorem append_time (a b x : ℕ) : T^[a+b] x=T^[b] (T^[a] x) := by
  rw [Nat.add_comm,iterate_add_apply]

private theorem signed_add (a b x : ℕ) : signed (a+b) x=signed a x+signed b (T^[a] x) := by
  simp only [signed,shortcutOddCount_add,Nat.cast_add]
  ring

private theorem laps (k : ℕ) : T^[2*k] 1=1 ∧ shortcutOddCount (2*k) 1=k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ,append_time,shortcutOddCount_add,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

private theorem lap_signed {d : ℕ} (visit : T^[d] 1=1) : signed d 1=0 := by
  let k:=d/2
  have div := Nat.mod_add_div d 2
  change d%2+2*k=d at div
  rcases Nat.mod_two_eq_zero_or_one d with h|h
  · rw [show d=2*k by omega,signed,(laps k).2]
    push_cast
    ring
  · rw [show d=2*k+1 by omega,append_time,(laps k).1] at visit
    exact (by decide : T^[1] 1≠1) visit |>.elim

/-- Any two visits to 1 give the same signed clock. -/
theorem visit_independent {a b x : ℕ} (ha : T^[a] x=1) (hb : T^[b] x=1) :
    signed a x=signed b x := by
  have ordered {a b : ℕ} (aa : T^[a] x=1) (bb : T^[b] x=1) (le : a≤b) :
      signed a x=signed b x := by
    have later : T^[b-a] 1=1 := by
      calc
        T^[b-a] 1 = T^[b-a] (T^[a] x) := congrArg (T^[b-a]) aa.symm
        _ = T^[b] x := by rw [←iterate_add_apply,Nat.sub_add_cancel le]
        _ = 1 := bb
    calc
      signed a x=signed a x+signed (b-a) (T^[a] x) := by rw [aa,lap_signed later,add_zero]
      _=signed b x := by rw [←signed_add,show a+(b-a)=b by omega]
  exact (le_total a b).elim (ordered ha hb) (fun le=>(ordered hb ha le).symm)

/-- The specified clock and odd-count differences at an actual common value. -/
def Aligned (x y h g : ℕ) : Prop :=
  ∃ i, T^[i] x=T^[i+h] y ∧ shortcutOddCount (i+h) y=shortcutOddCount i x+g

/-- The signed-clock test for the two required differences. In the forward
construction both chosen witnesses end at 1 after explicit nonnegative
numbers of extra laps. -/
theorem aligned_iff {x y h g a b : ℕ} (hx : T^[a] x=1) (hy : T^[b] y=1) :
    Aligned x y h g ↔ signed b y-signed a x=(h:ℤ)-2*(g:ℤ) := by
  constructor
  · rintro ⟨i,hit,count⟩
    let tail:=a+i
    have ex : T^[i+tail] x=1 := by
      rw [show i+tail=a+2*i by dsimp [tail];omega,append_time,hx,(laps i).1]
    have ey : T^[(i+h)+tail] y=1 := by rw [append_time,←hit,←append_time,ex]
    have sx:=visit_independent hx ex
    have sy:=visit_independent hy ey
    rw [sx,sy,signed_add (i+h) tail y,signed_add i tail x,←hit]
    simp only [signed,Nat.cast_add,count]
    omega
  · intro test
    let ox:=shortcutOddCount a x
    let oy:=shortcutOddCount b y
    have times : a+2*oy+h=b+2*(ox+g) := by
      dsimp [ox,oy];unfold signed at test;omega
    refine ⟨a+2*oy,?_,?_⟩
    · rw [times,append_time a _ x,append_time b _ y,hx,hy,(laps oy).1,(laps (ox+g)).1]
    · rw [times,shortcutOddCount_add a _ x,shortcutOddCount_add b _ y,hx,hy,
        (laps oy).2,(laps (ox+g)).2]
      dsimp [ox,oy];omega

/-- Fixed clocks on some full dyadic subprogression through the two anchors. -/
def Uniform (x y h g : ℕ) : Prop :=
  ∃ i j H, ∀ k : ℕ, T^[i] (x+2^H*(3^g*k))=T^[j] (y+2^H*(2^h*k))

private theorem vtwo (a b : ℕ) : ((2:ℕ)^a*3^b).factorization 2=a := by
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_pow]
  simp [Finsupp.smul_apply,show (3:ℕ).factorization 2=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]

/-- Uniformity forces both clock differences. Two evaluations of the
ordinary maps recover the intercept and the slope. -/
theorem uniform_iff_aligned {x y h g : ℕ} : Uniform x y h g ↔ Aligned x y h g := by
  constructor
  · rintro ⟨i,j,H,ray⟩
    have zero : T^[i] x=T^[j] y := by simpa using ray 0
    have second := ray (2^(i+j))
    rw [show 2^H*(3^g*2^(i+j))=2^i*(2^H*(2^j*3^g)) by rw [pow_add];ring,
      show 2^H*(2^h*2^(i+j))=2^j*(2^H*2^(i+h)) by rw [pow_add,pow_add];ring,
      shortcutIterate_add_pow,shortcutIterate_add_pow,zero] at second
    have slope:=Nat.add_left_cancel second
    simp only [shortcutSlope_eq_three_pow] at slope
    have scaled : 2^H*(2^j*3^(shortcutOddCount i x+g))=
        2^H*(2^(i+h)*3^(shortcutOddCount j y)) := by
      rw [pow_add (3:ℕ)]
      convert slope using 1 <;> ring
    have rates:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^H) scaled
    have lengths:=congrArg (fun n : ℕ=>n.factorization 2) rates
    simp only [vtwo] at lengths
    subst j
    have counts:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^(i+h)) rates
    exact ⟨i,zero,(Nat.pow_right_injective (by decide : 2≤3) counts).symm⟩
  · rintro ⟨i,hit,count⟩
    refine ⟨i,i+h,i,fun k=>?_⟩
    rw [show 2^i*(2^h*k)=2^(i+h)*k by rw [pow_add,Nat.mul_assoc],
      shortcutIterate_add_pow,shortcutIterate_add_pow,hit,shortcutSlope_eq_three_pow,
      shortcutSlope_eq_three_pow,count,pow_add,Nat.mul_assoc]

/-- One scalar identity decides this entire affine extension problem at
any pair of anchors with specified finite visits to 1. -/
theorem criterion {x y h g a b : ℕ} (hx : T^[a] x=1) (hy : T^[b] y=1) :
    Uniform x y h g ↔ signed b y-signed a x=(h:ℤ)-2*(g:ℤ) :=
  uniform_iff_aligned.trans (aligned_iff hx hy)

#print axioms visit_independent
#print axioms criterion
end CollatzConjecture.OriginalTerminatingPairSlope

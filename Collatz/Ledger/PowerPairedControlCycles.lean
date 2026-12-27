import Collatz.Ledger.PowerPairedControlFloor

/-!
# Every rational periodic control has an excluded neighbourhood

At a positive centre, an integer in a sufficiently deep binary
class is forced to equal the centre. At a negative cycle, a
sufficiently deep ternary class yields a smaller positive predecessor.
Neither argument assumes that the proposed integer is periodic.
-/
namespace CollatzConjecture.PowerPairedControls
open PowerPairedGaps (Data U Reverse)
open PowerCofactorJoins (B)
open PowerPairedLists (Chosen)
open PowerLeftRay (iterate)
set_option maxHeartbeats 5200000
set_option maxRecDepth 64000

variable {D p a b c h k j r t v n K : ℕ} {s : Data}


theorem ratio (o : 0<a) (l : a<b) (M : ℕ) : ∃ i : ℕ, M*a^i < b^i := by
  have h (i : ℕ) : i*a^i ≤ a*b^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = a*(i*a^i+a^i) := by ring
        _ ≤ a*(a*b^i+b^i) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add ih (Nat.pow_le_pow_left l.le _))
        _ = a*((a+1)*b^i) := by ring
        _ ≤ a*(b*b^i) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l)
        _ = _ := by ring
  refine ⟨M*a+1,?_⟩
  suffices y : a*(M*a^(M*a+1))<a*b^(M*a+1) from Nat.lt_of_mul_lt_mul_left y
  calc
    _ = M*a*a^(M*a+1) := by ring
    _ < (M*a+1)*a^(M*a+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ _ := h _

theorem pos_scale (o : D%2=1) (e : word false D p h=some (a,r)) :
    3^r*p ≤ 2^h*a := by
  induction h generalizing p r with
  | zero => simp [word] at e; obtain ⟨rfl,rfl⟩:=e; simp
  | succ k ih =>
    by_cases j : p%2=0
    · simp only [word,ite_eq_left j] at e
      calc
        _ = 2*(3^r*(p/2)) := by rw [mul_left_comm 2,show 2*(p/2)=p by omega]
        _ ≤ 2*(2^k*a) := Nat.mul_le_mul_left _ (ih e)
        _ = _ := by ring
    simp [word,j] at e
    obtain ⟨v,z,rfl⟩:=e
    calc
      _ = 3^v*(3*p) := by ring
      _ ≤ 3^v*(2*((3*p+D)/2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(3^v*((3*p+D)/2)) := by ring
      _ ≤ 2*(2^k*a) := Nat.mul_le_mul_left _ (ih z)
      _ = _ := by ring

theorem neg_scale (e : word true D p h=some (a,r)) :
    2^h*a ≤ 3^r*p := by
  induction h generalizing p r with
  | zero => simp [word] at e; obtain ⟨rfl,rfl⟩:=e; simp
  | succ k ih =>
    by_cases j : p%2=0
    · simp only [word,ite_eq_left j] at e
      calc
        _ = 2*(2^k*a) := by ring
        _ ≤ 2*(3^r*(p/2)) := Nat.mul_le_mul_left _ (ih e)
        _ = _ := by rw [mul_left_comm,show 2*(p/2)=p by omega]
    have l : D≤3*p := by by_contra! z; simp [word,j,z] at e
    simp [word,j,not_lt.mpr l] at e
    obtain ⟨v,z,rfl⟩:=e
    calc
      _ = 2*(2^k*a) := by ring
      _ ≤ 2*(3^v*((3*p-D)/2)) := Nat.mul_le_mul_left _ (ih z)
      _ = 3^v*(2*((3*p-D)/2)) := by ring
      _ ≤ 3^v*(3*p) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

theorem separate (u : 0<h) (r : ℕ) : 3^r ≠ 2^h := by
  have y:=PowerPairedHeight.odd_three (u:=1) (by decide) r
  rw [mul_one] at y
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero u.ne'
  rw [pow_succ]
  omega

theorem Fwd.exclude (f : Fwd D p a k j) (c : Fwd D a a h r)
    (l : 3^r<2^h) (K : ℕ) :
    ∃ L : ℕ, p < 2^(k+h*L) ∧
      ∀ {s : Data} {n : ℕ}, U s → Rejected s n K →
        D*n%2^(k+h*L)=p → D*n=p := by
  obtain ⟨L,y⟩:=ratio (by positivity) l (p+K*(a+3^j))
  rw [← pow_mul,← pow_mul] at y
  have z : p+K*(a+3^(j+r*L)) < 2^(k+h*L) := by
    have v : 1 ≤ 3^(r*L) := (by positivity : 0 < 3^(r*L))
    rw [pow_add 3,pow_add 2]
    calc
      _ ≤ (p+K*(a+3^j))*3^(r*L) := by
        have w:=Nat.mul_le_mul_left (p+K*a) v
        rw [mul_one] at w
        calc
          _ = p+K*a+K*3^j*3^(r*L) := by ring
          _ ≤ (p+K*a)*3^(r*L)+K*3^j*3^(r*L) := Nat.add_le_add_right w _
          _ = _ := by ring
      _ < 2^(h*L) := y
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  rw [mul_add] at z
  refine ⟨L,by omega,?_⟩
  intro s n u x
  exact x.exact u (f.append (c.repeat_word L)) (by omega) (by omega) (by rw [mul_add]; omega)

theorem positive (o : D%2=1) (f : word false D p k=some (a,j))
    (c : word false D a h=some (a,r)) (v : 0<a) (t : 0<h) (K : ℕ) :
    ∃ L : ℕ, p < 2^(k+h*L) ∧
      ∀ {s : Data} {n : ℕ}, U s → Rejected s n K →
        D*n%2^(k+h*L)=p → D*n=p := by
  apply (forward o f).exclude (forward o c) _ K
  exact lt_of_le_of_ne (Nat.le_of_mul_le_mul_right (pos_scale o c) v) (separate t r)

theorem Rev.exclude (d : 0<D) (c : Rev D a a h r) (l : 2^h<3^r) (K : ℕ) :
    ∃ L : ℕ, ∀ {s : Data} {n : ℕ}, U s → Rejected s n K → ¬3^(r*L) ∣ D*n+a := by
  obtain ⟨L,y⟩:=ratio (by positivity) l (K+a)
  rw [← pow_mul,← pow_mul,add_mul] at y
  have v := Nat.le_mul_of_pos_right a (by positivity : 0<2^(h*L))
  refine ⟨L,?_⟩
  intro s n u x
  exact x.negative u (c.repeat_word L) d (by omega) (by omega)

theorem negative (o : D%2=1) (y : D%3≠0)
    (c : word true D a h=some (a,r)) (v : 0<a) (t : 0<h) (K : ℕ) :
    ∃ L : ℕ, ∀ {s : Data} {n : ℕ}, U s → Rejected s n K → ¬3^(r*L) ∣ D*n+a := by
  apply (reverse o y c).exclude (by omega) _ K
  exact lt_of_le_of_ne (Nat.le_of_mul_le_mul_right (neg_scale c) v) (separate t r).symm

#print axioms ratio
#print axioms pos_scale
#print axioms neg_scale
#print axioms separate
#print axioms Fwd.exclude
#print axioms positive
#print axioms Rev.exclude
#print axioms negative
end CollatzConjecture.PowerPairedControls

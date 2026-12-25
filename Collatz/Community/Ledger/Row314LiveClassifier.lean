import Collatz.Community.Ledger.Row314SignedClassifier

/-!
# Exhaustive signed affine classification on the power window

This is the complete finite classifier from n-3ca310853b, using the
earlier Row314SignedClassifier definitions. Every witness index q is
included. Signed trajectories may have arbitrary finite lengths.
Only their specified counts and the published slope, phase and
denominator conditions are imposed.

The key to a kernel check is to run the minus arm first, splitting a
whole arithmetic progression only when the current stride is odd. The
budget cap discards the entire progression if its smallest magnitude
is too large. When just one candidate can survive, collapse the stride.
The search returns false on fuel exhaustion. Soundness is independent
of the supplied fuel. The zero arm is tested only at exact hits.

No price follows from physical contact alone. Original discounts need
the separate selector and owner checks.
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace CollatzConjecture.Row314SignedClassifier

/-- Parameter b here is the magnitude of the nonpositive numerator. -/
def Listed (o : Bool) (e r b : ℕ) : Bool :=
  o && ((e == 18 && r == 16 && b == 10131568286) ||
        (e == 32 && r == 26 && b == 10138958391808819886) ||
        (e == 32 && r == 28 && b == 67161497438770012622))

def allow (o : Bool) (e r b : ℕ) : Bool :=
  Listed o e r b ||
   !(if o then zeroAccF (3^e) 10000 (e-2) (9*(-(b:ℤ))-3^e)
     else zeroAccF (3^e) 10000 e (-(b:ℤ)))

/-- Cap prunes an entire residue class of the minus arm. A positive
stride w tracks the image of one step t in numerator magnitude. -/
def scan (d : ℕ) (ok : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
 | 0, _, _, _, _, _ => false
 | fuel+1, cap, n, w, b, t =>
   if cap < n then true
   else if n ≤ d then
     (if n == d && cap == d then ok b else true) &&
     (if w == 0 then true else scan d ok fuel cap (n+w) w (b+t) t)
   else if cap < n+w then
     if n%2 == 0 then scan d ok fuel (cap/2) (n/2) 0 b 0
     else scan d ok fuel cap ((3*n-d)/2) 0 b 0
   else if w%2 == 1 then
     scan d ok fuel cap n (2*w) b (2*t) &&
     scan d ok fuel cap (n+w) (2*w) (b+t) (2*t)
   else if n%2 == 0 then scan d ok fuel (cap/2) (n/2) (w/2) b t
   else scan d ok fuel cap ((3*n-d)/2) (3*w/2) b t

end CollatzConjecture.Row314SignedClassifier


namespace CollatzConjecture.Row314SignedClassifier

private def SoundAt (d : ℕ) (ok : ℕ → Bool) (fuel : ℕ) : Prop :=
  ∀ {n w b t a k l : ℕ}, (w=0 → t=0) →
    scan d ok fuel (2^a*d) n w b t=true →
    minusAccF (d:ℤ) l a (-((n+w*k:ℕ):ℤ))=true → ok (b+t*k)=true

private theorem endpoint {d x l a : ℕ} (stop : x≤d)
    (h : minusAccF (d:ℤ) l a (-(x:ℤ))=true) : x=d ∧ a=0 := by
  cases l with
  | zero => simp only [minusAccF_zero,decide_eq_true_eq] at h; omega
  | succ l =>
    have off : ¬ (-(x:ℤ) < -(d:ℤ) ∧ a ≠ 0) := by omega
    rw [minusAccF_succ,ite_eq_right off] at h
    obtain ⟨_,_⟩ := of_decide_eq_true h
    omega

private theorem even_step {d fuel : ℕ} {ok : ℕ → Bool}
    (ih : SoundAt d ok fuel) (odd : d%2=1) {n w b t a k l : ℕ}
    (above : d<n) (par : w%2=0) (stride : w=0 → t=0)
    (run : (if n%2 == 0 then scan d ok fuel ((2^a*d)/2) (n/2) (w/2) b t
      else scan d ok fuel (2^a*d) ((3*n-d)/2) (3*w/2) b t)=true)
    (acc : minusAccF (d:ℤ) l a (-((n+w*k:ℕ):ℤ))=true) : ok (b+t*k)=true := by
  have more : d<n+w*k := by omega
  cases l with
  | zero => simp only [minusAccF_zero,decide_eq_true_eq] at acc; omega
  | succ l =>
    cases a with
    | zero => simp [minusAccF_succ] at acc; omega
    | succ a =>
      have guard : -((n+w*k:ℕ):ℤ)< -(d:ℤ) ∧ a+1≠0 := by omega
      rw [minusAccF_succ,ite_eq_left guard] at acc
      have parity : (n+w*k)%2=n%2 := by rw [Nat.add_mod,Nat.mul_mod,par]; simp
      by_cases p : n%2=0
      · simp only [p,beq_self_eq_true,ite_true] at run
        have ep : (-((n+w*k:ℕ):ℤ))%2=0 := by omega
        rw [ite_eq_left ep] at acc
        have w2 : w=2*(w/2) := by omega
        have prod : w*k=2*((w/2)*k) := by rw [←Nat.mul_assoc,←w2]
        have nx : -((n+w*k:ℕ):ℤ)/2 = -((n/2+(w/2)*k:ℕ):ℤ) := by omega
        rw [nx] at acc
        have cap : 2^(a+1)*d/2=2^a*d := by rw [pow_succ',Nat.mul_assoc]; omega
        rw [cap] at run
        exact ih (fun h => stride (by omega)) run acc
      · have p' : n%2=1 := by omega
        simp only [p',show ((1:ℕ)==0)=false by decide,Bool.false_eq_true,ite_false] at run
        have op : ¬(-((n+w*k:ℕ):ℤ))%2=0 := by omega
        rw [ite_eq_right op] at acc
        have w2 : 3*w=2*(3*w/2) := by omega
        have prod : 3*(w*k)=2*((3*w/2)*k) := by calc
          _ = (3*w)*k := (Nat.mul_assoc _ _ _).symm
          _ = (2*(3*w/2))*k := congrArg (· * k) w2
          _ = _ := Nat.mul_assoc _ _ _
        have nx : (3*(-((n+w*k:ℕ):ℤ))+(d:ℤ))/2 =
            -(((3*n-d)/2+(3*w/2)*k:ℕ):ℤ) := by omega
        rw [nx] at acc
        exact ih (fun h => stride (by omega)) run acc

theorem scan_sound {d : ℕ} {ok : ℕ → Bool} (hd : 0 < d) (odd : d % 2 = 1)
    {fuel n w b t : ℕ} (stride : w=0 → t=0) {a k l : ℕ}
    (run : scan d ok fuel (2^a*d) n w b t = true)
    (acc : minusAccF (d:ℤ) l a (-((n+w*k:ℕ):ℤ)) = true) : ok (b+t*k) = true := by
  suffices hall : ∀ h : ℕ, SoundAt d ok h by exact hall fuel stride run acc
  intro h
  induction h with
  | zero => intro n w b t a k l stride run; simp [scan] at run
  | succ h ih =>
    intro n w b t a k l stride run acc
    have bd := minusAccF_lb (by exact_mod_cast hd : 0<(d:ℤ)) (by exact_mod_cast odd) l a _ acc
    have bound : n+w*k≤2^a*d := by
      exact_mod_cast (show ((n+w*k:ℕ):ℤ)≤(2:ℤ)^a*d by linarith only [bd])
    rw [scan,ite_eq_right (by omega : ¬ 2^a*d<n)] at run
    by_cases low : n≤d
    · rw [ite_eq_left low,Bool.and_eq_true] at run
      obtain ⟨first,tail⟩ := run
      have head : ∀ (he : minusAccF (d:ℤ) l a (-(n:ℤ))=true), ok b=true := by
        intro he
        obtain ⟨rfl,rfl⟩ := endpoint low he
        simpa using first
      by_cases zw : w=0
      · have tz := stride zw
        simp only [zw,zero_mul,add_zero] at acc
        simpa [tz] using head acc
      · simp [zw] at tail
        cases k with
        | zero => simp only [Nat.mul_zero,Nat.add_zero] at acc ⊢; exact head acc
        | succ k =>
          have next : (n+w)+w*k=n+w*(k+1) := by ring
          rw [←next] at acc
          have got := ih stride tail acc
          simpa only [Nat.mul_succ,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm] using got
    · rw [ite_eq_right low] at run
      by_cases only : 2^a*d<n+w
      · rw [ite_eq_left only] at run
        have kz : k=0 := by
          by_contra! hz
          have hpos : 0<k := by omega
          have := Nat.le_mul_of_pos_right w hpos
          omega
        subst k
        simp only [Nat.mul_zero,Nat.add_zero] at acc ⊢
        apply even_step (w:=0) (t:=0) (k:=0) (a:=a) (l:=l) (n:=n) ih odd (by omega) rfl (by simp)
        · simpa using run
        · simpa using acc
      · rw [ite_eq_right only] at run
        by_cases ow : w%2=1
        · simp only [ow,beq_self_eq_true,ite_true,Bool.and_eq_true] at run
          have twice : ∀ (t k : ℕ), 2*t*k=t*(2*k) := by intro t k; ring
          by_cases ek : k%2=0
          · have ke : k=2*(k/2) := by omega
            have nn : n+2*w*(k/2)=n+w*k := by rw [twice,←ke]
            have bb : b+2*t*(k/2)=b+t*k := by rw [twice,←ke]
            rw [←nn] at acc
            rw [←bb]
            exact ih (fun z => by have := stride (by omega); omega) run.1 acc
          · have ke : k=2*(k/2)+1 := by omega
            have side (n w : ℕ) : n+w+2*w*(k/2)=n+w*k := by
              calc
                _ = n+w*(2*(k/2)+1) := by ring
                _ = _ := by rw [←ke]
            rw [←side n w] at acc
            rw [←side b t]
            exact ih (fun z => by have := stride (by omega); omega) run.2 acc
        · have we : w%2=0 := by omega
          simp only [we,show ((0:ℕ)==1)=false by decide,Bool.false_eq_true,ite_false] at run
          exact even_step ih odd (by omega) we stride run acc

#print axioms scan_sound
end CollatzConjecture.Row314SignedClassifier

namespace CollatzConjecture.Row314SignedClassifier
def quick (d : ℕ) (ok : ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ _ => false)
    (fun _ f cap n w b t =>
      bif Nat.ble n cap then
        bif Nat.ble n d then
          (bif Nat.beq n d && Nat.beq cap d then ok b else true) &&
          (bif Nat.beq w 0 then true else f cap (Nat.add n w) w (Nat.add b t) t)
        else bif Nat.ble (Nat.add n w) cap then
          bif Nat.beq (Nat.mod w 2) 1 then
            f cap n (Nat.add w w) b (Nat.add t t) &&
            f cap (Nat.add n w) (Nat.add w w) (Nat.add b t) (Nat.add t t)
          else bif Nat.beq (Nat.mod n 2) 0 then
            f (Nat.div cap 2) (Nat.div n 2) (Nat.div w 2) b t
          else f cap (Nat.div (Nat.sub (Nat.mul 3 n) d) 2) (Nat.div (Nat.mul 3 w) 2) b t
        else bif Nat.beq (Nat.mod n 2) 0 then f (Nat.div cap 2) (Nat.div n 2) 0 b 0
        else f cap (Nat.div (Nat.sub (Nat.mul 3 n) d) 2) 0 b 0
      else true) fuel
end CollatzConjecture.Row314SignedClassifier

namespace CollatzConjecture.Row314SignedClassifier

private theorem bool_ite {α : Type*} (c : Bool) (x y : α) :
    (bif c then x else y) = (if c then x else y) := by cases c <;> rfl

theorem quick_eq (d : ℕ) (ok : ℕ → Bool) (fuel cap n w b t : ℕ) :
    quick d ok fuel cap n w b t = scan d ok fuel cap n w b t := by
  induction fuel generalizing cap n w b t with
  | zero => rfl
  | succ fuel ih =>
    have ih' : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool) _ _ fuel =
        scan d ok fuel := funext fun c => funext fun n => funext fun w => funext fun b =>
          funext fun t => ih c n w b t
    dsimp only [quick]
    rw [ih']
    simp only [scan,bool_ite,two_mul,Nat.ble_eq]
    by_cases outer : cap<n
    · simp [outer,not_le.mpr outer]
    · have inner := le_of_not_gt outer
      by_cases short : cap<n+w
      · simp [outer,inner,short,not_le.mpr short]
        rfl
      · simp [outer,inner,short,le_of_not_gt short]
        rfl

#print axioms quick_eq
end CollatzConjecture.Row314SignedClassifier

namespace CollatzConjecture.Row314SignedClassifier

def expo (o : Bool) (e r : ℕ) := r+e+(if o then 2 else 0)
def residue (o : Bool) (e r : ℕ) :=
  (2^expo o e r*11137921367446976+206*3^e)%(288*3^e)
def verify (o : Bool) (e r a z : ℕ) : Bool :=
  let d := 3^e
  let b := residue o e r + (288*d)*a
  let t := (288*d)*z
  if 2^expo o e r < 4096*d then
    if o then quick d (allow true e r) 112 (2^r*d) b t b t
    else quick d (allow false e r) 112 (2^r*d) (9*b+d) (9*t) b t
  else true

def testAt (i a z : ℕ) := verify (i%2 == 1) (i/64) (i/2%32) a z

def batch (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => testAt (lo+n) 0 1 && batch lo n
end CollatzConjecture.Row314SignedClassifier

namespace CollatzConjecture.Row314SignedClassifier

def Safe (o : Bool) (e r b : ℕ) : Prop :=
  ∀ l : ℕ, 2^expo o e r < 4096*3^e →
    minusAccF ((3^e : ℕ):ℤ) l r (-((if o then b else 9*b+3^e : ℕ):ℤ)) = true →
    allow o e r b = true

theorem one {o : Bool} {e r a z : ℕ} (run : verify o e r a z = true) (k : ℕ) :
    Safe o e r (residue o e r + (288*3^e)*(a+z*k)) := by
  intro l small acc
  have hd : 0 < 3^e := by positivity
  have odd : 3^e%2=1 := by
    obtain ⟨w,v⟩ := (show Odd ((3:ℕ)^e) from (show Odd (3:ℕ) from ⟨1, rfl⟩).pow)
    omega
  unfold verify at run
  simp only [ite_eq_left small] at run
  rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc _ z k] at acc ⊢
  cases o with
  | true =>
    simp only [ite_true,quick_eq] at run acc
    exact scan_sound hd odd id run acc
  | false =>
    simp only [Bool.false_eq_true,ite_false,quick_eq] at run acc
    have h := @scan_sound _ _ hd odd _ _ _ _ _ (fun h => by omega) _ k l run
    apply h
    convert acc using 4
    ring1

def Cell (i a z : ℕ) : Prop :=
  ∀ k, Safe (i%2 == 1) (i/64) (i/2%32)
    (residue (i%2 == 1) (i/64) (i/2%32) + (288*3^(i/64))*(a+z*k))

theorem single {i a z : ℕ} (h : testAt i a z = true) : Cell i a z := one h

theorem fork {i a z : ℕ} (h : Cell i a (z+z)) (g : Cell i (a+z) (z+z)) :
    Cell i a z := by
  intro k
  rcases Nat.even_or_odd k with ⟨l,rfl⟩|⟨l,rfl⟩
  · rw [show a+z*(l+l)=a+(z+z)*l by ring]; exact h l
  · rw [show a+z*(2*l+1)=(a+z)+(z+z)*l by ring]; exact g l

def Band (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → Cell i 0 1

theorem group {lo n : ℕ} (h : batch lo n = true) : Band lo (lo+n) := by
  induction n with
  | zero => intro i l q; omega
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at h
    intro i l q
    by_cases t : i = lo+n
    · subst i; exact single h.1
    · exact ih h.2 i l (by omega)

theorem point {i : ℕ} (h : Cell i 0 1) : Band i (i+1) := by
  intro j a b
  rwa [show j=i by omega]

theorem join {lo m hi : ℕ} (a : Band lo m) (b : Band m hi) : Band lo hi := by
  intro i l r
  rcases lt_or_ge i m with t|t
  · exact a i l t
  · exact b i t r

end CollatzConjecture.Row314SignedClassifier


namespace CollatzConjecture.Row314SignedClassifier

/-- Acceptance by the zero-arm checker has a uniform fuel bound.
An even step lowers the binary magnitude bound by one. An odd step
can raise it by one but consumes one unit of the odd-step budget. -/
theorem zero_trim {d n : ℤ} (hd : 0 < d) {k o f l : ℕ}
    (bound : -(2:ℤ)^k ≤ n) (room : k+2*o ≤ f)
    (h : zeroAccF d l o n = true) : zeroAccF d f o n = true := by
  induction l generalizing n k o f with
  | zero =>
    rw [zeroAccF] at h
    have hz : n = 0 := of_decide_eq_true h
    subst n
    cases f <;> simp [zeroAccF]
  | succ l ih =>
    rw [zeroAccF] at h
    by_cases hg : n < 0 ∧ o ≠ 0
    · cases f with
      | zero => omega
      | succ f =>
        rw [ite_eq_left hg] at h
        rw [zeroAccF, ite_eq_left hg]
        by_cases he : n % 2 = 0
        · rw [ite_eq_left he] at h ⊢
          cases k with
          | zero =>
            rw [pow_zero] at bound
            omega
          | succ k =>
            rw [pow_succ] at bound
            exact ih (k := k) (by omega) (by omega) h
        · rw [ite_eq_right he] at h ⊢
          have hp : 0 < (2:ℤ)^k := by positivity
          exact ih (k := k+1) (by rw [pow_succ]; omega) (by omega) h
    · rw [ite_eq_right hg] at h
      have hz : n = 0 := of_decide_eq_true h
      subst n
      cases f <;> simp [zeroAccF]

#print axioms zero_trim

end CollatzConjecture.Row314SignedClassifier


namespace CollatzConjecture.Row314SignedClassifier

/-- Scale to the largest denominator before bounding the even budget. -/
theorem range_r {e r j : ℕ} (he : e ≤ 32) (small : 2^(r+e+j) < 4096*3^e) :
    r < 32 := by
  by_contra! hr
  have bad : 2^64 < 2^64 := by
    calc
      _ ≤ 2^(r+e+j) * 2^(32-e) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ < 4096 * 3^e * 2^(32-e) := Nat.mul_lt_mul_of_pos_right small (by positivity)
      _ ≤ 4096 * 3^e * 3^(32-e) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 4096 * 3^32 := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le he]
      _ ≤ 2^64 := by decide
  exact (lt_irrefl _ bad)

theorem minus_start {d n : ℤ} {fuel a : ℕ} (h : minusAccF d fuel a n = true) :
    n ≤ -d := by
  cases fuel with
  | zero =>
    rw [minusAccF_zero] at h
    exact (of_decide_eq_true h).1.le
  | succ fuel =>
    rw [minusAccF_succ] at h
    split at h
    · rename_i g
      exact g.1.le
    · exact (of_decide_eq_true h).1.le

theorem zero_start {d n : ℤ} {fuel o : ℕ} (h : zeroAccF d fuel o n = true) :
    n ≤ 0 := by
  cases fuel with
  | zero =>
    rw [zeroAccF] at h
    exact (of_decide_eq_true h).le
  | succ fuel =>
    rw [zeroAccF] at h
    split at h
    · rename_i g
      exact g.1.le
    · exact (of_decide_eq_true h).le

theorem nonpositive {e r : ℕ} {b : ℤ}
    (h : acceptsStraight e r b = true ∨ acceptsCrossed e r b = true) : b ≤ 0 := by
  rcases h with h | h
  · unfold acceptsStraight at h
    rw [Bool.and_eq_true] at h
    exact (minus_start h.2).trans (neg_nonpos.mpr (by positivity))
  · unfold acceptsCrossed at h
    rw [Bool.and_eq_true] at h
    exact zero_start h.1

end CollatzConjecture.Row314SignedClassifier


/-!
# The live power of two and signed addresses at row 314

A binary recursion certifies both residues using only modular squarings.
Multiplying by the step of the progression fixes the initial residue,
even though the step itself is not a unit at this modulus.
-/

namespace CollatzConjecture.Row314SignedClassifier

private def binaryPow (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, n => (binaryPow m t (n/2) ^ 2 * 2^(n%2)) % m

private theorem binaryPow_spec (m t n : ℕ) (h : n < 2^t) :
    2^n ≡ binaryPow m t n [MOD m] := by
  induction t generalizing n with
  | zero =>
    have hn : n = 0 := by rw [pow_zero] at h; omega
    rw [hn,pow_zero,binaryPow]
  | succ t ih =>
    have hn : n/2 < 2^t := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rwa [pow_succ] at h)
    have step := ((ih (n/2) hn).pow 2).mul_right (2^(n%2))
    rw [← pow_mul, ← pow_add, show n/2*2+n%2 = n by omega] at step
    rw [binaryPow]
    exact step.trans (Nat.mod_modEq _ _).symm

private theorem initial :
    2^4660752673333325 ≡ 11137921367446976 [MOD 288*3^32] := by
  apply (binaryPow_spec (288*3^32) 53 4660752673333325 (by decide)).trans
  decide +kernel

private theorem advance :
    11137921367446976 * 2^11118121133111046 ≡ 11137921367446976 [MOD 288*3^32] := by
  apply ((binaryPow_spec (288*3^32) 54 11118121133111046 (by decide)).mul_left
    11137921367446976).trans
  decide +kernel

theorem phase (q : ℕ) :
    2^(4660752673333325+11118121133111046*q) ≡ 11137921367446976 [MOD 288*3^32] := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero]; exact initial
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_add]
    exact (ih.mul_right _).trans advance

/-- Here b is the magnitude of the negative intercept in the affine helper. -/
theorem address {e : ℕ} (he : e ≤ 32) (s q b c : ℕ)
    (val : 2^s*2^(4660752673333325+11118121133111046*q) = b + 3^e*c)
    (hc : c % 288 = 82) :
    b % (288*3^e) = (2^s*11137921367446976 + 206*3^e) % (288*3^e) := by
  have hzero : c+206 ≡ 0 [MOD 288] := by
    change (c+206) % 288 = 0 % 288
    omega
  have hsum := ((hzero.mul_right' (3^e)).add_left b)
  rw [add_mul,mul_comm c,zero_mul,add_zero,← add_assoc] at hsum
  have hdiv : 288*3^e ∣ 288*3^32 := Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 he)
  have h := ((phase q).of_dvd hdiv).mul_left (2^s)
  rw [val] at h
  exact hsum.symm.trans (h.add_right _)

#print axioms phase
#print axioms address

end CollatzConjecture.Row314SignedClassifier


namespace CollatzConjecture.Row314SignedClassifier

/-- Neither signed trajectory has a time cutoff. The two budgets count
odd steps on the zero arm and even steps on the minus arm respectively. -/
def Contact (o : Bool) (e r : ℕ) (b : ℤ) : Prop :=
  ∃ l m, zeroAccF (3^e) l (if o then e-2 else e) (if o then 9*b-3^e else b) = true ∧
    minusAccF (3^e) m r (if o then b else 9*b-3^e) = true

private theorem negative {o : Bool} {e r : ℕ} {b : ℤ} (h : Contact o e r b) :
    b ≤ 0 := by
  obtain ⟨l,m,z,v⟩ := h
  cases o
  · exact zero_start z
  · exact (minus_start v).trans (neg_nonpos.mpr (by positivity))

theorem enum {e r : ℕ} {o : Bool} (rows : Band 0 2112) (he : e ≤ 32) (hr : r < 32)
    (k : ℕ) : Safe o e r (residue o e r + 288*3^e*k) := by
  let i := 64*e+2*r+(if o then 1 else 0)
  have u := rows i (by omega) (by unfold i; split <;> omega) k
  have a : i/64=e := by unfold i; split <;> omega
  have v : i/2%32=r := by unfold i; split <;> omega
  have c : (i%2==1) = o := by
    cases o <;> simp [i] <;> omega
  simpa only [a,v,c,one_mul,zero_add] using u

theorem identified {e r b : ℕ} {o : Bool} (rows : Band 0 2112) (he : e ≤ 32)
    (small : 2^expo o e r < 4096*3^e)
    (modulus : b % (288*3^e) = residue o e r)
    (h : Contact o e r (-(b:ℤ))) :
    Listed o e r b = true := by
  have hr := range_r he small
  have paid : Safe o e r b := by
    have a := enum (o:=o) rows he hr (b/(288*3^e))
    rwa [← modulus,Nat.mod_add_div] at a
  obtain ⟨l,m,z,v⟩ := h
  have minus : minusAccF (↑(3^e : ℕ)) m r
      (-((if o then b else 9*b+3^e : ℕ):ℤ)) = true := by
    cases o <;> simp at v ⊢ <;> convert v using 2; ring
  have hd := (by positivity : 0 < (3:ℤ)^e)
  have odd : (3:ℤ)^e % 2 = 1 := by
    obtain ⟨u,hu⟩ := (show Odd ((3:ℤ)^e) from (show Odd (3:ℤ) from ⟨1,rfl⟩).pow)
    omega
  have low := minusAccF_lb hd odd m r _ v
  have cap : (2:ℤ)^r*3^e ≤ 2^32*3^32 := by
    gcongr <;> omega
  have cut : -(2:ℤ)^100 ≤ (if o then 9*(-(b:ℤ))-3^e else -(b:ℤ)) := by
    have bound : (3:ℤ)^e ≤ 3^32 := by gcongr; omega
    rw [neg_mul] at low
    have u : (2:ℤ)^r*3^e ≤ 7958661109946400884391936 := by exact cap.trans (by decide)
    have t : (3:ℤ)^e ≤ 1853020188851841 := by exact bound.trans (by decide)
    have hh : -(2:ℤ)^100 ≤ -100000000000000000000000000 := by decide
    apply le_trans hh
    cases o <;> simp only [Bool.false_eq_true,ite_false,ite_true] at low ⊢ <;> omega
  have tz := zero_trim hd cut (f:=10000) (by split <;> omega) z
  have a := paid m small minus
  cases o <;> simp only [allow,Bool.false_eq_true,ite_false,ite_true] at tz a <;> rw [tz] at a <;> simpa using a

def clock (q : ℕ) : ℕ := 4660752673333325+11118121133111046*q

def Candidates (o : Bool) (e r : ℕ) (b : ℤ) : Prop :=
  o = true ∧ ((e=18 ∧ r=16 ∧ b= -10131568286) ∨
  (e=32 ∧ r=26 ∧ b= -10138958391808819886) ∨
  (e=32 ∧ r=28 ∧ b= -67161497438770012622))

theorem classify_of_band (rows : Band 0 2112) {o : Bool} {e r q c : ℕ} {b : ℤ}
    (he : e ≤ 32) (small : 2^expo o e r < 4096*3^e) (live : c % 288 = 82)
    (val : (2:ℤ)^expo o e r * 2^clock q + b = 3^e*(c:ℤ))
    (h : Contact o e r b) : Candidates o e r b := by
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -b by have := negative h; omega)
  rw [show b= -(m:ℤ) by omega] at h val ⊢
  have g : (2:ℤ)^expo o e r * 2^clock q = (m:ℤ) + 3^e*(c:ℤ) := by omega
  have gn : 2^expo o e r * 2^clock q = m + 3^e*c := by exact_mod_cast g
  have z := identified rows he small (address he (expo o e r) q m c gn live) h
  simp only [Listed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at z
  unfold Candidates
  exact ⟨z.1,by omega⟩

#print axioms classify_of_band
end CollatzConjecture.Row314SignedClassifier

namespace CollatzConjecture.Row314SignedClassifier
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
private theorem box1 : batch 0 160 = true := by decide +kernel
private theorem box2 : batch 160 160 = true := by decide +kernel
private theorem box3 : batch 320 160 = true := by decide +kernel
private theorem box4 : batch 480 160 = true := by decide +kernel
private theorem box5 : batch 640 160 = true := by decide +kernel
private theorem box6 : batch 800 160 = true := by decide +kernel
private theorem box7 : batch 960 160 = true := by decide +kernel
private theorem box8 : batch 1120 73 = true := by decide +kernel
private theorem box9 : batch 1193 64 = true := by decide +kernel
private theorem box10 : batch 1257 5 = true := by decide +kernel
private theorem box11 : batch 1262 61 = true := by decide +kernel
private theorem box12 : batch 1323 60 = true := by decide +kernel
private theorem box13 : batch 1383 6 = true := by decide +kernel
private theorem box14 : batch 1389 3 = true := by decide +kernel
private theorem box15 : batch 1392 57 = true := by decide +kernel
private theorem box16 : batch 1449 4 = true := by decide +kernel
private theorem box17 : batch 1453 3 = true := by decide +kernel
private theorem box18 : batch 1456 57 = true := by decide +kernel
private theorem box19 : batch 1513 4 = true := by decide +kernel
private theorem box20 : batch 1517 2 = true := by decide +kernel
private theorem box21 : testAt 1519 0 2 = true := by decide +kernel
private theorem box22 : testAt 1519 1 2 = true := by decide +kernel
private theorem box23 : batch 1520 39 = true := by decide +kernel
private theorem box24 : batch 1559 20 = true := by decide +kernel
private theorem box25 : batch 1579 2 = true := by decide +kernel
private theorem box26 : batch 1581 2 = true := by decide +kernel
private theorem box27 : testAt 1583 0 2 = true := by decide +kernel
private theorem box28 : testAt 1583 1 2 = true := by decide +kernel
private theorem box29 : batch 1584 1 = true := by decide +kernel
private theorem box30 : testAt 1585 0 4 = true := by decide +kernel
private theorem box31 : testAt 1585 2 4 = true := by decide +kernel
private theorem box32 : testAt 1585 1 2 = true := by decide +kernel
private theorem box33 : batch 1586 2 = true := by decide +kernel
private theorem box34 : testAt 1588 0 2 = true := by decide +kernel
private theorem box35 : testAt 1588 1 2 = true := by decide +kernel
private theorem box36 : batch 1589 54 = true := by decide +kernel
private theorem box37 : batch 1643 2 = true := by decide +kernel
private theorem box38 : batch 1645 2 = true := by decide +kernel
private theorem box39 : testAt 1647 0 2 = true := by decide +kernel
private theorem box40 : testAt 1647 1 2 = true := by decide +kernel
private theorem box41 : batch 1648 1 = true := by decide +kernel
private theorem box42 : testAt 1649 0 4 = true := by decide +kernel
private theorem box43 : testAt 1649 2 4 = true := by decide +kernel
private theorem box44 : testAt 1649 1 2 = true := by decide +kernel
private theorem box45 : batch 1650 2 = true := by decide +kernel
private theorem box46 : testAt 1652 0 2 = true := by decide +kernel
private theorem box47 : testAt 1652 1 2 = true := by decide +kernel
private theorem box48 : batch 1653 54 = true := by decide +kernel
private theorem box49 : batch 1707 2 = true := by decide +kernel
private theorem box50 : batch 1709 2 = true := by decide +kernel
private theorem box51 : testAt 1711 0 2 = true := by decide +kernel
private theorem box52 : testAt 1711 1 2 = true := by decide +kernel
private theorem box53 : batch 1712 1 = true := by decide +kernel
private theorem box54 : testAt 1713 0 2 = true := by decide +kernel
private theorem box55 : testAt 1713 1 4 = true := by decide +kernel
private theorem box56 : testAt 1713 3 4 = true := by decide +kernel
private theorem box57 : batch 1714 1 = true := by decide +kernel
private theorem box58 : testAt 1715 0 4 = true := by decide +kernel
private theorem box59 : testAt 1715 2 8 = true := by decide +kernel
private theorem box60 : testAt 1715 6 8 = true := by decide +kernel
private theorem box61 : testAt 1715 1 4 = true := by decide +kernel
private theorem box62 : testAt 1715 3 4 = true := by decide +kernel
private theorem box63 : testAt 1716 0 2 = true := by decide +kernel
private theorem box64 : testAt 1716 1 2 = true := by decide +kernel
private theorem box65 : batch 1717 1 = true := by decide +kernel
private theorem box66 : testAt 1718 0 4 = true := by decide +kernel
private theorem box67 : testAt 1718 2 4 = true := by decide +kernel
private theorem box68 : testAt 1718 1 2 = true := by decide +kernel
private theorem box69 : batch 1719 52 = true := by decide +kernel
private theorem box70 : batch 1771 2 = true := by decide +kernel
private theorem box71 : batch 1773 2 = true := by decide +kernel
private theorem box72 : testAt 1775 0 2 = true := by decide +kernel
private theorem box73 : testAt 1775 1 2 = true := by decide +kernel
private theorem box74 : batch 1776 1 = true := by decide +kernel
private theorem box75 : testAt 1777 0 2 = true := by decide +kernel
private theorem box76 : testAt 1777 1 4 = true := by decide +kernel
private theorem box77 : testAt 1777 3 4 = true := by decide +kernel
private theorem box78 : batch 1778 1 = true := by decide +kernel
private theorem box79 : testAt 1779 0 4 = true := by decide +kernel
private theorem box80 : testAt 1779 2 8 = true := by decide +kernel
private theorem box81 : testAt 1779 6 8 = true := by decide +kernel
private theorem box82 : testAt 1779 1 4 = true := by decide +kernel
private theorem box83 : testAt 1779 3 4 = true := by decide +kernel
private theorem box84 : testAt 1780 0 2 = true := by decide +kernel
private theorem box85 : testAt 1780 1 2 = true := by decide +kernel
private theorem box86 : batch 1781 1 = true := by decide +kernel
private theorem box87 : testAt 1782 0 4 = true := by decide +kernel
private theorem box88 : testAt 1782 2 4 = true := by decide +kernel
private theorem box89 : testAt 1782 1 2 = true := by decide +kernel
private theorem box90 : batch 1783 52 = true := by decide +kernel
private theorem box91 : batch 1835 2 = true := by decide +kernel
private theorem box92 : batch 1837 2 = true := by decide +kernel
private theorem box93 : testAt 1839 0 2 = true := by decide +kernel
private theorem box94 : testAt 1839 1 2 = true := by decide +kernel
private theorem box95 : batch 1840 1 = true := by decide +kernel
private theorem box96 : testAt 1841 0 4 = true := by decide +kernel
private theorem box97 : testAt 1841 2 4 = true := by decide +kernel
private theorem box98 : testAt 1841 1 2 = true := by decide +kernel
private theorem box99 : batch 1842 1 = true := by decide +kernel
private theorem box100 : testAt 1843 0 4 = true := by decide +kernel
private theorem box101 : testAt 1843 2 4 = true := by decide +kernel
private theorem box102 : testAt 1843 1 4 = true := by decide +kernel
private theorem box103 : testAt 1843 3 8 = true := by decide +kernel
private theorem box104 : testAt 1843 7 8 = true := by decide +kernel
private theorem box105 : testAt 1844 0 2 = true := by decide +kernel
private theorem box106 : testAt 1844 1 2 = true := by decide +kernel
private theorem box107 : testAt 1845 0 8 = true := by decide +kernel
private theorem box108 : testAt 1845 4 8 = true := by decide +kernel
private theorem box109 : testAt 1845 2 16 = true := by decide +kernel
private theorem box110 : testAt 1845 10 16 = true := by decide +kernel
private theorem box111 : testAt 1845 6 8 = true := by decide +kernel
private theorem box112 : testAt 1845 1 8 = true := by decide +kernel
private theorem box113 : testAt 1845 5 8 = true := by decide +kernel
private theorem box114 : testAt 1845 3 8 = true := by decide +kernel
private theorem box115 : testAt 1845 7 8 = true := by decide +kernel
private theorem box116 : testAt 1846 0 2 = true := by decide +kernel
private theorem box117 : testAt 1846 1 4 = true := by decide +kernel
private theorem box118 : testAt 1846 3 4 = true := by decide +kernel
private theorem box119 : batch 1847 1 = true := by decide +kernel
private theorem box120 : testAt 1848 0 4 = true := by decide +kernel
private theorem box121 : testAt 1848 2 8 = true := by decide +kernel
private theorem box122 : testAt 1848 6 8 = true := by decide +kernel
private theorem box123 : testAt 1848 1 4 = true := by decide +kernel
private theorem box124 : testAt 1848 3 4 = true := by decide +kernel
private theorem box125 : batch 1849 50 = true := by decide +kernel
private theorem box126 : batch 1899 2 = true := by decide +kernel
private theorem box127 : batch 1901 2 = true := by decide +kernel
private theorem box128 : testAt 1903 0 2 = true := by decide +kernel
private theorem box129 : testAt 1903 1 2 = true := by decide +kernel
private theorem box130 : batch 1904 1 = true := by decide +kernel
private theorem box131 : testAt 1905 0 4 = true := by decide +kernel
private theorem box132 : testAt 1905 2 4 = true := by decide +kernel
private theorem box133 : testAt 1905 1 2 = true := by decide +kernel
private theorem box134 : batch 1906 1 = true := by decide +kernel
private theorem box135 : testAt 1907 0 4 = true := by decide +kernel
private theorem box136 : testAt 1907 2 4 = true := by decide +kernel
private theorem box137 : testAt 1907 1 8 = true := by decide +kernel
private theorem box138 : testAt 1907 5 8 = true := by decide +kernel
private theorem box139 : testAt 1907 3 4 = true := by decide +kernel
private theorem box140 : testAt 1908 0 2 = true := by decide +kernel
private theorem box141 : testAt 1908 1 2 = true := by decide +kernel
private theorem box142 : testAt 1909 0 8 = true := by decide +kernel
private theorem box143 : testAt 1909 4 8 = true := by decide +kernel
private theorem box144 : testAt 1909 2 8 = true := by decide +kernel
private theorem box145 : testAt 1909 6 8 = true := by decide +kernel
private theorem box146 : testAt 1909 1 8 = true := by decide +kernel
private theorem box147 : testAt 1909 5 16 = true := by decide +kernel
private theorem box148 : testAt 1909 13 16 = true := by decide +kernel
private theorem box149 : testAt 1909 3 8 = true := by decide +kernel
private theorem box150 : testAt 1909 7 8 = true := by decide +kernel
private theorem box151 : testAt 1910 0 2 = true := by decide +kernel
private theorem box152 : testAt 1910 1 4 = true := by decide +kernel
private theorem box153 : testAt 1910 3 4 = true := by decide +kernel
private theorem box154 : batch 1911 1 = true := by decide +kernel
private theorem box155 : testAt 1912 0 4 = true := by decide +kernel
private theorem box156 : testAt 1912 2 4 = true := by decide +kernel
private theorem box157 : testAt 1912 1 8 = true := by decide +kernel
private theorem box158 : testAt 1912 5 8 = true := by decide +kernel
private theorem box159 : testAt 1912 3 4 = true := by decide +kernel
private theorem box160 : batch 1913 50 = true := by decide +kernel
private theorem box161 : batch 1963 2 = true := by decide +kernel
private theorem box162 : batch 1965 2 = true := by decide +kernel
private theorem box163 : testAt 1967 0 2 = true := by decide +kernel
private theorem box164 : testAt 1967 1 2 = true := by decide +kernel
private theorem box165 : batch 1968 1 = true := by decide +kernel
private theorem box166 : testAt 1969 0 2 = true := by decide +kernel
private theorem box167 : testAt 1969 1 4 = true := by decide +kernel
private theorem box168 : testAt 1969 3 4 = true := by decide +kernel
private theorem box169 : batch 1970 1 = true := by decide +kernel
private theorem box170 : testAt 1971 0 4 = true := by decide +kernel
private theorem box171 : testAt 1971 2 8 = true := by decide +kernel
private theorem box172 : testAt 1971 6 8 = true := by decide +kernel
private theorem box173 : testAt 1971 1 4 = true := by decide +kernel
private theorem box174 : testAt 1971 3 4 = true := by decide +kernel
private theorem box175 : testAt 1972 0 2 = true := by decide +kernel
private theorem box176 : testAt 1972 1 2 = true := by decide +kernel
private theorem box177 : testAt 1973 0 16 = true := by decide +kernel
private theorem box178 : testAt 1973 8 16 = true := by decide +kernel
private theorem box179 : testAt 1973 4 8 = true := by decide +kernel
private theorem box180 : testAt 1973 2 8 = true := by decide +kernel
private theorem box181 : testAt 1973 6 8 = true := by decide +kernel
private theorem box182 : testAt 1973 1 8 = true := by decide +kernel
private theorem box183 : testAt 1973 5 8 = true := by decide +kernel
private theorem box184 : testAt 1973 3 8 = true := by decide +kernel
private theorem box185 : testAt 1973 7 8 = true := by decide +kernel
private theorem box186 : testAt 1974 0 4 = true := by decide +kernel
private theorem box187 : testAt 1974 2 4 = true := by decide +kernel
private theorem box188 : testAt 1974 1 2 = true := by decide +kernel
private theorem box189 : testAt 1975 0 16 = true := by decide +kernel
private theorem box190 : testAt 1975 8 16 = true := by decide +kernel
private theorem box191 : testAt 1975 4 16 = true := by decide +kernel
private theorem box192 : testAt 1975 12 16 = true := by decide +kernel
private theorem box193 : testAt 1975 2 16 = true := by decide +kernel
private theorem box194 : testAt 1975 10 16 = true := by decide +kernel
private theorem box195 : testAt 1975 6 8 = true := by decide +kernel
private theorem box196 : testAt 1975 1 16 = true := by decide +kernel
private theorem box197 : testAt 1975 9 16 = true := by decide +kernel
private theorem box198 : testAt 1975 5 16 = true := by decide +kernel
private theorem box199 : testAt 1975 13 16 = true := by decide +kernel
private theorem box200 : testAt 1975 3 32 = true := by decide +kernel
private theorem box201 : testAt 1975 19 32 = true := by decide +kernel
private theorem box202 : testAt 1975 11 16 = true := by decide +kernel
private theorem box203 : testAt 1975 7 16 = true := by decide +kernel
private theorem box204 : testAt 1975 15 16 = true := by decide +kernel
private theorem box205 : testAt 1976 0 8 = true := by decide +kernel
private theorem box206 : testAt 1976 4 8 = true := by decide +kernel
private theorem box207 : testAt 1976 2 4 = true := by decide +kernel
private theorem box208 : testAt 1976 1 4 = true := by decide +kernel
private theorem box209 : testAt 1976 3 4 = true := by decide +kernel
private theorem box210 : batch 1977 1 = true := by decide +kernel
private theorem box211 : testAt 1978 0 8 = true := by decide +kernel
private theorem box212 : testAt 1978 4 8 = true := by decide +kernel
private theorem box213 : testAt 1978 2 4 = true := by decide +kernel
private theorem box214 : testAt 1978 1 8 = true := by decide +kernel
private theorem box215 : testAt 1978 5 8 = true := by decide +kernel
private theorem box216 : testAt 1978 3 16 = true := by decide +kernel
private theorem box217 : testAt 1978 11 16 = true := by decide +kernel
private theorem box218 : testAt 1978 7 8 = true := by decide +kernel
private theorem box219 : batch 1979 48 = true := by decide +kernel
private theorem box220 : batch 2027 2 = true := by decide +kernel
private theorem box221 : batch 2029 2 = true := by decide +kernel
private theorem box222 : testAt 2031 0 2 = true := by decide +kernel
private theorem box223 : testAt 2031 1 2 = true := by decide +kernel
private theorem box224 : batch 2032 1 = true := by decide +kernel
private theorem box225 : testAt 2033 0 2 = true := by decide +kernel
private theorem box226 : testAt 2033 1 4 = true := by decide +kernel
private theorem box227 : testAt 2033 3 4 = true := by decide +kernel
private theorem box228 : batch 2034 1 = true := by decide +kernel
private theorem box229 : testAt 2035 0 4 = true := by decide +kernel
private theorem box230 : testAt 2035 2 4 = true := by decide +kernel
private theorem box231 : testAt 2035 1 4 = true := by decide +kernel
private theorem box232 : testAt 2035 3 8 = true := by decide +kernel
private theorem box233 : testAt 2035 7 8 = true := by decide +kernel
private theorem box234 : testAt 2036 0 2 = true := by decide +kernel
private theorem box235 : testAt 2036 1 2 = true := by decide +kernel
private theorem box236 : testAt 2037 0 8 = true := by decide +kernel
private theorem box237 : testAt 2037 4 8 = true := by decide +kernel
private theorem box238 : testAt 2037 2 8 = true := by decide +kernel
private theorem box239 : testAt 2037 6 8 = true := by decide +kernel
private theorem box240 : testAt 2037 1 16 = true := by decide +kernel
private theorem box241 : testAt 2037 9 16 = true := by decide +kernel
private theorem box242 : testAt 2037 5 8 = true := by decide +kernel
private theorem box243 : testAt 2037 3 8 = true := by decide +kernel
private theorem box244 : testAt 2037 7 8 = true := by decide +kernel
private theorem box245 : testAt 2038 0 2 = true := by decide +kernel
private theorem box246 : testAt 2038 1 4 = true := by decide +kernel
private theorem box247 : testAt 2038 3 4 = true := by decide +kernel
private theorem box248 : testAt 2039 0 16 = true := by decide +kernel
private theorem box249 : testAt 2039 8 16 = true := by decide +kernel
private theorem box250 : testAt 2039 4 16 = true := by decide +kernel
private theorem box251 : testAt 2039 12 16 = true := by decide +kernel
private theorem box252 : testAt 2039 2 16 = true := by decide +kernel
private theorem box253 : testAt 2039 10 16 = true := by decide +kernel
private theorem box254 : testAt 2039 6 32 = true := by decide +kernel
private theorem box255 : testAt 2039 22 32 = true := by decide +kernel
private theorem box256 : testAt 2039 14 16 = true := by decide +kernel
private theorem box257 : testAt 2039 1 8 = true := by decide +kernel
private theorem box258 : testAt 2039 5 16 = true := by decide +kernel
private theorem box259 : testAt 2039 13 16 = true := by decide +kernel
private theorem box260 : testAt 2039 3 16 = true := by decide +kernel
private theorem box261 : testAt 2039 11 16 = true := by decide +kernel
private theorem box262 : testAt 2039 7 16 = true := by decide +kernel
private theorem box263 : testAt 2039 15 16 = true := by decide +kernel
private theorem box264 : testAt 2040 0 4 = true := by decide +kernel
private theorem box265 : testAt 2040 2 4 = true := by decide +kernel
private theorem box266 : testAt 2040 1 8 = true := by decide +kernel
private theorem box267 : testAt 2040 5 8 = true := by decide +kernel
private theorem box268 : testAt 2040 3 4 = true := by decide +kernel
private theorem box269 : testAt 2041 0 32 = true := by decide +kernel
private theorem box270 : testAt 2041 16 64 = true := by decide +kernel
private theorem box271 : testAt 2041 48 64 = true := by decide +kernel
private theorem box272 : testAt 2041 8 32 = true := by decide +kernel
private theorem box273 : testAt 2041 24 32 = true := by decide +kernel
private theorem box274 : testAt 2041 4 32 = true := by decide +kernel
private theorem box275 : testAt 2041 20 32 = true := by decide +kernel
private theorem box276 : testAt 2041 12 32 = true := by decide +kernel
private theorem box277 : testAt 2041 28 32 = true := by decide +kernel
private theorem box278 : testAt 2041 2 32 = true := by decide +kernel
private theorem box279 : testAt 2041 18 32 = true := by decide +kernel
private theorem box280 : testAt 2041 10 32 = true := by decide +kernel
private theorem box281 : testAt 2041 26 32 = true := by decide +kernel
private theorem box282 : testAt 2041 6 16 = true := by decide +kernel
private theorem box283 : testAt 2041 14 32 = true := by decide +kernel
private theorem box284 : testAt 2041 30 32 = true := by decide +kernel
private theorem box285 : testAt 2041 1 32 = true := by decide +kernel
private theorem box286 : testAt 2041 17 32 = true := by decide +kernel
private theorem box287 : testAt 2041 9 32 = true := by decide +kernel
private theorem box288 : testAt 2041 25 32 = true := by decide +kernel
private theorem box289 : testAt 2041 5 32 = true := by decide +kernel
private theorem box290 : testAt 2041 21 32 = true := by decide +kernel
private theorem box291 : testAt 2041 13 16 = true := by decide +kernel
private theorem box292 : testAt 2041 3 16 = true := by decide +kernel
private theorem box293 : testAt 2041 11 16 = true := by decide +kernel
private theorem box294 : testAt 2041 7 16 = true := by decide +kernel
private theorem box295 : testAt 2041 15 32 = true := by decide +kernel
private theorem box296 : testAt 2041 31 32 = true := by decide +kernel
private theorem box297 : testAt 2042 0 8 = true := by decide +kernel
private theorem box298 : testAt 2042 4 8 = true := by decide +kernel
private theorem box299 : testAt 2042 2 8 = true := by decide +kernel
private theorem box300 : testAt 2042 6 16 = true := by decide +kernel
private theorem box301 : testAt 2042 14 16 = true := by decide +kernel
private theorem box302 : testAt 2042 1 4 = true := by decide +kernel
private theorem box303 : testAt 2042 3 8 = true := by decide +kernel
private theorem box304 : testAt 2042 7 8 = true := by decide +kernel
private theorem box305 : batch 2043 1 = true := by decide +kernel
private theorem box306 : testAt 2044 0 32 = true := by decide +kernel
private theorem box307 : testAt 2044 16 32 = true := by decide +kernel
private theorem box308 : testAt 2044 8 16 = true := by decide +kernel
private theorem box309 : testAt 2044 4 16 = true := by decide +kernel
private theorem box310 : testAt 2044 12 16 = true := by decide +kernel
private theorem box311 : testAt 2044 2 16 = true := by decide +kernel
private theorem box312 : testAt 2044 10 16 = true := by decide +kernel
private theorem box313 : testAt 2044 6 8 = true := by decide +kernel
private theorem box314 : testAt 2044 1 16 = true := by decide +kernel
private theorem box315 : testAt 2044 9 16 = true := by decide +kernel
private theorem box316 : testAt 2044 5 8 = true := by decide +kernel
private theorem box317 : testAt 2044 3 8 = true := by decide +kernel
private theorem box318 : testAt 2044 7 8 = true := by decide +kernel
private theorem box319 : batch 2045 46 = true := by decide +kernel
private theorem box320 : batch 2091 2 = true := by decide +kernel
private theorem box321 : batch 2093 2 = true := by decide +kernel
private theorem box322 : testAt 2095 0 2 = true := by decide +kernel
private theorem box323 : testAt 2095 1 2 = true := by decide +kernel
private theorem box324 : batch 2096 1 = true := by decide +kernel
private theorem box325 : testAt 2097 0 2 = true := by decide +kernel
private theorem box326 : testAt 2097 1 4 = true := by decide +kernel
private theorem box327 : testAt 2097 3 4 = true := by decide +kernel
private theorem box328 : batch 2098 1 = true := by decide +kernel
private theorem box329 : testAt 2099 0 4 = true := by decide +kernel
private theorem box330 : testAt 2099 2 8 = true := by decide +kernel
private theorem box331 : testAt 2099 6 8 = true := by decide +kernel
private theorem box332 : testAt 2099 1 4 = true := by decide +kernel
private theorem box333 : testAt 2099 3 4 = true := by decide +kernel
private theorem box334 : testAt 2100 0 2 = true := by decide +kernel
private theorem box335 : testAt 2100 1 2 = true := by decide +kernel
private theorem box336 : testAt 2101 0 8 = true := by decide +kernel
private theorem box337 : testAt 2101 4 8 = true := by decide +kernel
private theorem box338 : testAt 2101 2 8 = true := by decide +kernel
private theorem box339 : testAt 2101 6 8 = true := by decide +kernel
private theorem box340 : testAt 2101 1 8 = true := by decide +kernel
private theorem box341 : testAt 2101 5 8 = true := by decide +kernel
private theorem box342 : testAt 2101 3 8 = true := by decide +kernel
private theorem box343 : testAt 2101 7 16 = true := by decide +kernel
private theorem box344 : testAt 2101 15 16 = true := by decide +kernel
private theorem box345 : testAt 2102 0 4 = true := by decide +kernel
private theorem box346 : testAt 2102 2 4 = true := by decide +kernel
private theorem box347 : testAt 2102 1 2 = true := by decide +kernel
private theorem box348 : testAt 2103 0 16 = true := by decide +kernel
private theorem box349 : testAt 2103 8 16 = true := by decide +kernel
private theorem box350 : testAt 2103 4 16 = true := by decide +kernel
private theorem box351 : testAt 2103 12 16 = true := by decide +kernel
private theorem box352 : testAt 2103 2 16 = true := by decide +kernel
private theorem box353 : testAt 2103 10 16 = true := by decide +kernel
private theorem box354 : testAt 2103 6 8 = true := by decide +kernel
private theorem box355 : testAt 2103 1 16 = true := by decide +kernel
private theorem box356 : testAt 2103 9 16 = true := by decide +kernel
private theorem box357 : testAt 2103 5 16 = true := by decide +kernel
private theorem box358 : testAt 2103 13 16 = true := by decide +kernel
private theorem box359 : testAt 2103 3 32 = true := by decide +kernel
private theorem box360 : testAt 2103 19 32 = true := by decide +kernel
private theorem box361 : testAt 2103 11 16 = true := by decide +kernel
private theorem box362 : testAt 2103 7 16 = true := by decide +kernel
private theorem box363 : testAt 2103 15 16 = true := by decide +kernel
private theorem box364 : testAt 2104 0 4 = true := by decide +kernel
private theorem box365 : testAt 2104 2 4 = true := by decide +kernel
private theorem box366 : testAt 2104 1 4 = true := by decide +kernel
private theorem box367 : testAt 2104 3 8 = true := by decide +kernel
private theorem box368 : testAt 2104 7 8 = true := by decide +kernel
private theorem box369 : testAt 2105 0 16 = true := by decide +kernel
private theorem box370 : testAt 2105 8 32 = true := by decide +kernel
private theorem box371 : testAt 2105 24 32 = true := by decide +kernel
private theorem box372 : testAt 2105 4 16 = true := by decide +kernel
private theorem box373 : testAt 2105 12 16 = true := by decide +kernel
private theorem box374 : testAt 2105 2 32 = true := by decide +kernel
private theorem box375 : testAt 2105 18 32 = true := by decide +kernel
private theorem box376 : testAt 2105 10 32 = true := by decide +kernel
private theorem box377 : testAt 2105 26 32 = true := by decide +kernel
private theorem box378 : testAt 2105 6 16 = true := by decide +kernel
private theorem box379 : testAt 2105 14 32 = true := by decide +kernel
private theorem box380 : testAt 2105 30 32 = true := by decide +kernel
private theorem box381 : testAt 2105 1 32 = true := by decide +kernel
private theorem box382 : testAt 2105 17 32 = true := by decide +kernel
private theorem box383 : testAt 2105 9 64 = true := by decide +kernel
private theorem box384 : testAt 2105 41 64 = true := by decide +kernel
private theorem box385 : testAt 2105 25 32 = true := by decide +kernel
private theorem box386 : testAt 2105 5 32 = true := by decide +kernel
private theorem box387 : testAt 2105 21 32 = true := by decide +kernel
private theorem box388 : testAt 2105 13 32 = true := by decide +kernel
private theorem box389 : testAt 2105 29 32 = true := by decide +kernel
private theorem box390 : testAt 2105 3 32 = true := by decide +kernel
private theorem box391 : testAt 2105 19 32 = true := by decide +kernel
private theorem box392 : testAt 2105 11 32 = true := by decide +kernel
private theorem box393 : testAt 2105 27 32 = true := by decide +kernel
private theorem box394 : testAt 2105 7 32 = true := by decide +kernel
private theorem box395 : testAt 2105 23 32 = true := by decide +kernel
private theorem box396 : testAt 2105 15 16 = true := by decide +kernel
private theorem box397 : testAt 2106 0 8 = true := by decide +kernel
private theorem box398 : testAt 2106 4 8 = true := by decide +kernel
private theorem box399 : testAt 2106 2 4 = true := by decide +kernel
private theorem box400 : testAt 2106 1 8 = true := by decide +kernel
private theorem box401 : testAt 2106 5 8 = true := by decide +kernel
private theorem box402 : testAt 2106 3 16 = true := by decide +kernel
private theorem box403 : testAt 2106 11 16 = true := by decide +kernel
private theorem box404 : testAt 2106 7 8 = true := by decide +kernel
private theorem box405 : batch 2107 1 = true := by decide +kernel
private theorem box406 : testAt 2108 0 8 = true := by decide +kernel
private theorem box407 : testAt 2108 4 8 = true := by decide +kernel
private theorem box408 : testAt 2108 2 16 = true := by decide +kernel
private theorem box409 : testAt 2108 10 16 = true := by decide +kernel
private theorem box410 : testAt 2108 6 8 = true := by decide +kernel
private theorem box411 : testAt 2108 1 16 = true := by decide +kernel
private theorem box412 : testAt 2108 9 32 = true := by decide +kernel
private theorem box413 : testAt 2108 25 32 = true := by decide +kernel
private theorem box414 : testAt 2108 5 16 = true := by decide +kernel
private theorem box415 : testAt 2108 13 16 = true := by decide +kernel
private theorem box416 : testAt 2108 3 16 = true := by decide +kernel
private theorem box417 : testAt 2108 11 16 = true := by decide +kernel
private theorem box418 : testAt 2108 7 16 = true := by decide +kernel
private theorem box419 : testAt 2108 15 16 = true := by decide +kernel
private theorem box420 : batch 2109 3 = true := by decide +kernel
theorem all_rows : Band 0 2112 :=
    (join (join (join (join (join (join (join (group box1)
    (group box2))
    (join (group box3)
    (group box4)))
    (join (join (group box5)
    (group box6))
    (join (group box7)
    (group box8))))
    (join (join (join (group box9)
    (group box10))
    (join (group box11)
    (group box12)))
    (join (join (group box13)
    (group box14))
    (join (group box15)
    (join (group box16)
    (group box17))))))
    (join (join (join (join (group box18)
    (group box19))
    (join (group box20)
    (point (@fork 1519 0 1 (single box21) (single box22)))))
    (join (join (group box23)
    (group box24))
    (join (group box25)
    (group box26))))
    (join (join (join (point (@fork 1583 0 1 (single box27) (single box28)))
    (group box29))
    (join (point (@fork 1585 0 1 (@fork 1585 0 2 (single box30) (single box31)) (single box32)))
    (group box33)))
    (join (join (point (@fork 1588 0 1 (single box34) (single box35)))
    (group box36))
    (join (group box37)
    (join (group box38)
    (point (@fork 1647 0 1 (single box39) (single box40)))))))))
    (join (join (join (join (join (group box41)
    (point (@fork 1649 0 1 (@fork 1649 0 2 (single box42) (single box43)) (single box44))))
    (join (group box45)
    (point (@fork 1652 0 1 (single box46) (single box47)))))
    (join (join (group box48)
    (group box49))
    (join (group box50)
    (point (@fork 1711 0 1 (single box51) (single box52))))))
    (join (join (join (group box53)
    (point (@fork 1713 0 1 (single box54) (@fork 1713 1 2 (single box55) (single box56)))))
    (join (group box57)
    (point (@fork 1715 0 1 (@fork 1715 0 2 (single box58) (@fork 1715 2 4 (single box59) (single box60))) (@fork 1715 1 2 (single box61) (single box62))))))
    (join (join (point (@fork 1716 0 1 (single box63) (single box64)))
    (group box65))
    (join (point (@fork 1718 0 1 (@fork 1718 0 2 (single box66) (single box67)) (single box68)))
    (join (group box69)
    (group box70))))))
    (join (join (join (join (group box71)
    (point (@fork 1775 0 1 (single box72) (single box73))))
    (join (group box74)
    (point (@fork 1777 0 1 (single box75) (@fork 1777 1 2 (single box76) (single box77))))))
    (join (join (group box78)
    (point (@fork 1779 0 1 (@fork 1779 0 2 (single box79) (@fork 1779 2 4 (single box80) (single box81))) (@fork 1779 1 2 (single box82) (single box83)))))
    (join (point (@fork 1780 0 1 (single box84) (single box85)))
    (group box86))))
    (join (join (join (point (@fork 1782 0 1 (@fork 1782 0 2 (single box87) (single box88)) (single box89)))
    (group box90))
    (join (group box91)
    (group box92)))
    (join (join (point (@fork 1839 0 1 (single box93) (single box94)))
    (group box95))
    (join (point (@fork 1841 0 1 (@fork 1841 0 2 (single box96) (single box97)) (single box98)))
    (join (group box99)
    (point (@fork 1843 0 1 (@fork 1843 0 2 (single box100) (single box101)) (@fork 1843 1 2 (single box102) (@fork 1843 3 4 (single box103) (single box104))))))))))))
    (join (join (join (join (join (join (point (@fork 1844 0 1 (single box105) (single box106)))
    (point (@fork 1845 0 1 (@fork 1845 0 2 (@fork 1845 0 4 (single box107) (single box108)) (@fork 1845 2 4 (@fork 1845 2 8 (single box109) (single box110)) (single box111))) (@fork 1845 1 2 (@fork 1845 1 4 (single box112) (single box113)) (@fork 1845 3 4 (single box114) (single box115))))))
    (join (point (@fork 1846 0 1 (single box116) (@fork 1846 1 2 (single box117) (single box118))))
    (group box119)))
    (join (join (point (@fork 1848 0 1 (@fork 1848 0 2 (single box120) (@fork 1848 2 4 (single box121) (single box122))) (@fork 1848 1 2 (single box123) (single box124))))
    (group box125))
    (join (group box126)
    (group box127))))
    (join (join (join (point (@fork 1903 0 1 (single box128) (single box129)))
    (group box130))
    (join (point (@fork 1905 0 1 (@fork 1905 0 2 (single box131) (single box132)) (single box133)))
    (group box134)))
    (join (join (point (@fork 1907 0 1 (@fork 1907 0 2 (single box135) (single box136)) (@fork 1907 1 2 (@fork 1907 1 4 (single box137) (single box138)) (single box139))))
    (point (@fork 1908 0 1 (single box140) (single box141))))
    (join (point (@fork 1909 0 1 (@fork 1909 0 2 (@fork 1909 0 4 (single box142) (single box143)) (@fork 1909 2 4 (single box144) (single box145))) (@fork 1909 1 2 (@fork 1909 1 4 (single box146) (@fork 1909 5 8 (single box147) (single box148))) (@fork 1909 3 4 (single box149) (single box150)))))
    (join (point (@fork 1910 0 1 (single box151) (@fork 1910 1 2 (single box152) (single box153))))
    (group box154))))))
    (join (join (join (join (point (@fork 1912 0 1 (@fork 1912 0 2 (single box155) (single box156)) (@fork 1912 1 2 (@fork 1912 1 4 (single box157) (single box158)) (single box159))))
    (group box160))
    (join (group box161)
    (group box162)))
    (join (join (point (@fork 1967 0 1 (single box163) (single box164)))
    (group box165))
    (join (point (@fork 1969 0 1 (single box166) (@fork 1969 1 2 (single box167) (single box168))))
    (group box169))))
    (join (join (join (point (@fork 1971 0 1 (@fork 1971 0 2 (single box170) (@fork 1971 2 4 (single box171) (single box172))) (@fork 1971 1 2 (single box173) (single box174))))
    (point (@fork 1972 0 1 (single box175) (single box176))))
    (join (point (@fork 1973 0 1 (@fork 1973 0 2 (@fork 1973 0 4 (@fork 1973 0 8 (single box177) (single box178)) (single box179)) (@fork 1973 2 4 (single box180) (single box181))) (@fork 1973 1 2 (@fork 1973 1 4 (single box182) (single box183)) (@fork 1973 3 4 (single box184) (single box185)))))
    (point (@fork 1974 0 1 (@fork 1974 0 2 (single box186) (single box187)) (single box188)))))
    (join (join (point (@fork 1975 0 1 (@fork 1975 0 2 (@fork 1975 0 4 (@fork 1975 0 8 (single box189) (single box190)) (@fork 1975 4 8 (single box191) (single box192))) (@fork 1975 2 4 (@fork 1975 2 8 (single box193) (single box194)) (single box195))) (@fork 1975 1 2 (@fork 1975 1 4 (@fork 1975 1 8 (single box196) (single box197)) (@fork 1975 5 8 (single box198) (single box199))) (@fork 1975 3 4 (@fork 1975 3 8 (@fork 1975 3 16 (single box200) (single box201)) (single box202)) (@fork 1975 7 8 (single box203) (single box204))))))
    (point (@fork 1976 0 1 (@fork 1976 0 2 (@fork 1976 0 4 (single box205) (single box206)) (single box207)) (@fork 1976 1 2 (single box208) (single box209)))))
    (join (group box210)
    (join (point (@fork 1978 0 1 (@fork 1978 0 2 (@fork 1978 0 4 (single box211) (single box212)) (single box213)) (@fork 1978 1 2 (@fork 1978 1 4 (single box214) (single box215)) (@fork 1978 3 4 (@fork 1978 3 8 (single box216) (single box217)) (single box218)))))
    (group box219)))))))
    (join (join (join (join (join (group box220)
    (group box221))
    (join (point (@fork 2031 0 1 (single box222) (single box223)))
    (group box224)))
    (join (join (point (@fork 2033 0 1 (single box225) (@fork 2033 1 2 (single box226) (single box227))))
    (group box228))
    (join (point (@fork 2035 0 1 (@fork 2035 0 2 (single box229) (single box230)) (@fork 2035 1 2 (single box231) (@fork 2035 3 4 (single box232) (single box233)))))
    (point (@fork 2036 0 1 (single box234) (single box235))))))
    (join (join (join (point (@fork 2037 0 1 (@fork 2037 0 2 (@fork 2037 0 4 (single box236) (single box237)) (@fork 2037 2 4 (single box238) (single box239))) (@fork 2037 1 2 (@fork 2037 1 4 (@fork 2037 1 8 (single box240) (single box241)) (single box242)) (@fork 2037 3 4 (single box243) (single box244)))))
    (point (@fork 2038 0 1 (single box245) (@fork 2038 1 2 (single box246) (single box247)))))
    (join (point (@fork 2039 0 1 (@fork 2039 0 2 (@fork 2039 0 4 (@fork 2039 0 8 (single box248) (single box249)) (@fork 2039 4 8 (single box250) (single box251))) (@fork 2039 2 4 (@fork 2039 2 8 (single box252) (single box253)) (@fork 2039 6 8 (@fork 2039 6 16 (single box254) (single box255)) (single box256)))) (@fork 2039 1 2 (@fork 2039 1 4 (single box257) (@fork 2039 5 8 (single box258) (single box259))) (@fork 2039 3 4 (@fork 2039 3 8 (single box260) (single box261)) (@fork 2039 7 8 (single box262) (single box263))))))
    (point (@fork 2040 0 1 (@fork 2040 0 2 (single box264) (single box265)) (@fork 2040 1 2 (@fork 2040 1 4 (single box266) (single box267)) (single box268))))))
    (join (join (point (@fork 2041 0 1 (@fork 2041 0 2 (@fork 2041 0 4 (@fork 2041 0 8 (@fork 2041 0 16 (single box269) (@fork 2041 16 32 (single box270) (single box271))) (@fork 2041 8 16 (single box272) (single box273))) (@fork 2041 4 8 (@fork 2041 4 16 (single box274) (single box275)) (@fork 2041 12 16 (single box276) (single box277)))) (@fork 2041 2 4 (@fork 2041 2 8 (@fork 2041 2 16 (single box278) (single box279)) (@fork 2041 10 16 (single box280) (single box281))) (@fork 2041 6 8 (single box282) (@fork 2041 14 16 (single box283) (single box284))))) (@fork 2041 1 2 (@fork 2041 1 4 (@fork 2041 1 8 (@fork 2041 1 16 (single box285) (single box286)) (@fork 2041 9 16 (single box287) (single box288))) (@fork 2041 5 8 (@fork 2041 5 16 (single box289) (single box290)) (single box291))) (@fork 2041 3 4 (@fork 2041 3 8 (single box292) (single box293)) (@fork 2041 7 8 (single box294) (@fork 2041 15 16 (single box295) (single box296)))))))
    (point (@fork 2042 0 1 (@fork 2042 0 2 (@fork 2042 0 4 (single box297) (single box298)) (@fork 2042 2 4 (single box299) (@fork 2042 6 8 (single box300) (single box301)))) (@fork 2042 1 2 (single box302) (@fork 2042 3 4 (single box303) (single box304))))))
    (join (group box305)
    (join (point (@fork 2044 0 1 (@fork 2044 0 2 (@fork 2044 0 4 (@fork 2044 0 8 (@fork 2044 0 16 (single box306) (single box307)) (single box308)) (@fork 2044 4 8 (single box309) (single box310))) (@fork 2044 2 4 (@fork 2044 2 8 (single box311) (single box312)) (single box313))) (@fork 2044 1 2 (@fork 2044 1 4 (@fork 2044 1 8 (single box314) (single box315)) (single box316)) (@fork 2044 3 4 (single box317) (single box318)))))
    (group box319))))))
    (join (join (join (join (group box320)
    (group box321))
    (join (point (@fork 2095 0 1 (single box322) (single box323)))
    (group box324)))
    (join (join (point (@fork 2097 0 1 (single box325) (@fork 2097 1 2 (single box326) (single box327))))
    (group box328))
    (join (point (@fork 2099 0 1 (@fork 2099 0 2 (single box329) (@fork 2099 2 4 (single box330) (single box331))) (@fork 2099 1 2 (single box332) (single box333))))
    (point (@fork 2100 0 1 (single box334) (single box335))))))
    (join (join (join (point (@fork 2101 0 1 (@fork 2101 0 2 (@fork 2101 0 4 (single box336) (single box337)) (@fork 2101 2 4 (single box338) (single box339))) (@fork 2101 1 2 (@fork 2101 1 4 (single box340) (single box341)) (@fork 2101 3 4 (single box342) (@fork 2101 7 8 (single box343) (single box344))))))
    (point (@fork 2102 0 1 (@fork 2102 0 2 (single box345) (single box346)) (single box347))))
    (join (point (@fork 2103 0 1 (@fork 2103 0 2 (@fork 2103 0 4 (@fork 2103 0 8 (single box348) (single box349)) (@fork 2103 4 8 (single box350) (single box351))) (@fork 2103 2 4 (@fork 2103 2 8 (single box352) (single box353)) (single box354))) (@fork 2103 1 2 (@fork 2103 1 4 (@fork 2103 1 8 (single box355) (single box356)) (@fork 2103 5 8 (single box357) (single box358))) (@fork 2103 3 4 (@fork 2103 3 8 (@fork 2103 3 16 (single box359) (single box360)) (single box361)) (@fork 2103 7 8 (single box362) (single box363))))))
    (point (@fork 2104 0 1 (@fork 2104 0 2 (single box364) (single box365)) (@fork 2104 1 2 (single box366) (@fork 2104 3 4 (single box367) (single box368)))))))
    (join (join (point (@fork 2105 0 1 (@fork 2105 0 2 (@fork 2105 0 4 (@fork 2105 0 8 (single box369) (@fork 2105 8 16 (single box370) (single box371))) (@fork 2105 4 8 (single box372) (single box373))) (@fork 2105 2 4 (@fork 2105 2 8 (@fork 2105 2 16 (single box374) (single box375)) (@fork 2105 10 16 (single box376) (single box377))) (@fork 2105 6 8 (single box378) (@fork 2105 14 16 (single box379) (single box380))))) (@fork 2105 1 2 (@fork 2105 1 4 (@fork 2105 1 8 (@fork 2105 1 16 (single box381) (single box382)) (@fork 2105 9 16 (@fork 2105 9 32 (single box383) (single box384)) (single box385))) (@fork 2105 5 8 (@fork 2105 5 16 (single box386) (single box387)) (@fork 2105 13 16 (single box388) (single box389)))) (@fork 2105 3 4 (@fork 2105 3 8 (@fork 2105 3 16 (single box390) (single box391)) (@fork 2105 11 16 (single box392) (single box393))) (@fork 2105 7 8 (@fork 2105 7 16 (single box394) (single box395)) (single box396))))))
    (point (@fork 2106 0 1 (@fork 2106 0 2 (@fork 2106 0 4 (single box397) (single box398)) (single box399)) (@fork 2106 1 2 (@fork 2106 1 4 (single box400) (single box401)) (@fork 2106 3 4 (@fork 2106 3 8 (single box402) (single box403)) (single box404))))))
    (join (group box405)
    (join (point (@fork 2108 0 1 (@fork 2108 0 2 (@fork 2108 0 4 (single box406) (single box407)) (@fork 2108 2 4 (@fork 2108 2 8 (single box408) (single box409)) (single box410))) (@fork 2108 1 2 (@fork 2108 1 4 (@fork 2108 1 8 (single box411) (@fork 2108 9 16 (single box412) (single box413))) (@fork 2108 5 8 (single box414) (single box415))) (@fork 2108 3 4 (@fork 2108 3 8 (single box416) (single box417)) (@fork 2108 7 8 (single box418) (single box419))))))
    (group box420)))))))))
#print axioms all_rows
end CollatzConjecture.Row314SignedClassifier
namespace CollatzConjecture.Row314SignedClassifier

theorem Candidates.contact {o : Bool} {e r : ℕ} {b : ℤ}
    (h : Candidates o e r b) : Contact o e r b := by
  obtain ⟨rfl,h⟩ := h
  have h0 : acceptsStraight e r b = true := by
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact buyer_accepts
    · exact c0_accepts
    · exact c1_accepts
  unfold acceptsStraight at h0
  rw [Bool.and_eq_true] at h0
  exact ⟨10000,10000,h0⟩

/-- Both orientations, every physical witness index and no time bound
on either word. The hypotheses only impose the stated slope, phase and
denominator conditions, without assuming any terminal discount. -/
theorem live_iff {o : Bool} {e r q c : ℕ} {b : ℤ}
    (he : e ≤ 32) (small : 2^expo o e r < 4096*3^e) (live : c % 288 = 82)
    (val : (2:ℤ)^expo o e r * 2^clock q + b = 3^e*(c:ℤ)) :
    Contact o e r b ↔ Candidates o e r b :=
  ⟨classify_of_band all_rows he small live val, Candidates.contact⟩

theorem ordinary {o : Bool} {e r q c : ℕ} {b : ℤ}
    (he : e ≤ 32) (small : 2^expo o e r < 178*3^e) (live : c % 288 = 82)
    (val : (2:ℤ)^expo o e r * 2^clock q + b = 3^e*(c:ℤ))
    (h : Contact o e r b) :
    o = true ∧ e = 18 ∧ r = 16 ∧ b = -10131568286 := by
  have cheap : 2^expo o e r < 4096*3^e := by omega
  obtain ⟨rfl,v⟩ := (live_iff he cheap live val).mp h
  rcases v with v|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,v⟩
  · exact False.elim ((by decide : ¬ 2^expo true 32 26 < 178*3^32) small)
  · exact False.elim ((by decide : ¬ 2^expo true 32 28 < 178*3^32) small)

#print axioms live_iff
#print axioms ordinary
end CollatzConjecture.Row314SignedClassifier
